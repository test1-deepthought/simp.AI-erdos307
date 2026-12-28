#!/usr/bin/env python3
"""Build the interactive proof graph data for the published Erdős #307 snapshot.

The current graph is built from:
  proofs/current/plan.json       goals, statuses, parent/dependency/relation edges
  proofs/current/manifest.json   exact Lean source file mapping
  proofs/current/verified/*.lean source-level declaration references
  proofs/current/frontier.json   open frontier and route metadata
  proofs/current/axiom-audit.json optional verification audit

Historical graphs are built from snapshots/runs/*/plan.json so the viewer can
replay earlier snapshots without a server.

Usage:
  python3 scripts/build_proof_graph.py --output-dir graph
"""
from __future__ import annotations

import argparse
import collections
import json
import re
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
REPOSITORY = "test1-deepthought/simp.AI-erdos307"

DECLARATION_RE = re.compile(r"(?m)^\s*(?:private\s+)?(?:theorem|lemma|def)\s+([A-Za-z_][A-Za-z0-9_'.]*)")
IDENTIFIER_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
STRING_RE = re.compile(r'"(?:\\.|[^"\\\n])*"')


def read_json(path: Path) -> Any | None:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None


def classify(goal: dict[str, Any]) -> str:
    if goal.get("status") == "verified":
        return "verified"
    if goal.get("refutedBy"):
        return "refuted"
    if goal.get("supersededBy") or goal.get("superseded") is True:
        return "superseded"
    if goal.get("status") in {"refuted", "superseded"}:
        return str(goal["status"])
    return "pending"


def mask_lean(text: str) -> str:
    """Remove Lean comments and strings before extracting identifier references."""
    out: list[str] = []
    i = 0
    depth = 0
    line_comment = False
    length = len(text)
    while i < length:
        if line_comment:
            if text[i] == "\n":
                line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
                out.append("  ")
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
                out.append("  ")
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
            out.append("  ")
        elif text.startswith("--", i):
            line_comment = True
            i += 2
            out.append("  ")
        elif text[i] == '"':
            match = STRING_RE.match(text, i)
            if match:
                out.append(" " * len(match.group(0)))
                i = match.end()
            else:
                out.append(" ")
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def safe_relative(root: Path, relative: str) -> Path | None:
    try:
        path = (root / relative).resolve()
        path.relative_to(root.resolve())
        return path
    except (OSError, ValueError):
        return None


def build_graph(
    plan: dict[str, Any],
    manifest: dict[str, Any] | None,
    repo_root: Path,
    extract_references: bool,
) -> dict[str, Any]:
    goals = [goal for goal in plan.get("goals", []) if isinstance(goal, dict) and goal.get("name")]
    names = {str(goal["name"]) for goal in goals}
    target_name = str(plan.get("targetName") or "erdos307")
    if target_name not in names:
        names.add(target_name)

    manifest_entries: dict[str, dict[str, Any]] = {}
    declarations: dict[str, str] = {}
    if manifest:
        for entry in manifest.get("entries", []):
            if not isinstance(entry, dict) or not entry.get("goal"):
                continue
            goal = str(entry["goal"])
            if entry.get("role") == "current" or goal not in manifest_entries:
                manifest_entries[goal] = entry
        for goal, entry in manifest_entries.items():
            declaration = str(entry.get("declaration") or "").strip()
            if declaration:
                declarations[declaration] = goal

    nodes: dict[str, dict[str, Any]] = {}
    for goal in goals:
        name = str(goal["name"])
        entry = manifest_entries.get(name, {})
        status = classify(goal)
        node: dict[str, Any] = {
            "id": name,
            "label": name,
            "status": status,
            "role": goal.get("role"),
            "parent": goal.get("parent"),
            "statement": goal.get("statement"),
            "use": goal.get("use"),
            "verifiedAt": goal.get("verifiedAt"),
            "sha256": goal.get("sha256"),
            "refutedBy": goal.get("refutedBy"),
            "supersededBy": goal.get("supersededBy"),
        }
        if entry.get("file"):
            node["file"] = entry["file"]
            node["declaration"] = entry.get("declaration")
            node["verified_at"] = entry.get("verified_at")
            node["source_sha256"] = entry.get("file_sha256")
        if name == target_name:
            node["target"] = True
            node["statement"] = plan.get("target") or node.get("statement")
        nodes[name] = {key: value for key, value in node.items() if value is not None}

    if target_name not in nodes:
        nodes[target_name] = {
            "id": target_name,
            "label": target_name,
            "status": "verified" if plan.get("targetVerified") else "refuted" if plan.get("targetRefuted") else "pending",
            "role": "target",
            "target": True,
            "statement": plan.get("target"),
        }

    edge_map: dict[tuple[str, str, str, str], dict[str, Any]] = {}

    def add_edge(
        source: str,
        target: str,
        kind: str,
        **extra: Any,
    ) -> None:
        if not source or not target or source == target or source not in nodes or target not in nodes:
            return
        relation_id = str(extra.get("relationId") or "")
        key = (source, target, kind, relation_id)
        edge = {"source": source, "target": target, "kind": kind}
        edge.update({k: v for k, v in extra.items() if v is not None})
        edge_map[key] = edge

    for goal in goals:
        name = str(goal["name"])
        parent = goal.get("parent")
        if parent:
            add_edge(str(parent), name, "parent")
        for dependency in goal.get("dependsOn") or []:
            add_edge(str(dependency), name, "dependsOn")

    for relation in plan.get("relations", []):
        if not isinstance(relation, dict):
            continue
        conclusion = str(relation.get("conclusion") or "")
        relation_kind = str(relation.get("kind") or "relation")
        relation_id = str(relation.get("id") or "")
        status = relation.get("status")
        for premise in relation.get("premises") or []:
            add_edge(
                str(premise),
                conclusion,
                "relation",
                relationKind=relation_kind,
                relationId=relation_id,
                relationStatus=status,
                evidenceGoal=relation.get("evidenceGoal"),
            )
        evidence = relation.get("evidenceGoal")
        if evidence:
            add_edge(
                str(evidence),
                conclusion,
                "certificate",
                relationKind=relation_kind,
                relationId=relation_id,
                relationStatus=status,
            )

    reference_edges = 0
    if extract_references and manifest and declarations:
        unique_declarations: dict[str, str] = {}
        ambiguous = {name for name, count in collections.Counter(declarations.values()).items() if count > 1}
        for declaration, goal in declarations.items():
            if goal not in ambiguous:
                unique_declarations[declaration] = goal
        for goal in goals:
            name = str(goal["name"])
            entry = manifest_entries.get(name)
            if not entry or not entry.get("file"):
                continue
            path = safe_relative(repo_root, str(entry["file"]))
            if not path or not path.is_file():
                continue
            try:
                text = mask_lean(path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError):
                continue
            found: set[str] = set()
            for token in IDENTIFIER_RE.findall(text):
                other = unique_declarations.get(token)
                if other and other != name:
                    found.add(other)
            for other in sorted(found):
                before = len(edge_map)
                add_edge(other, name, "reference", approximate=True)
                if len(edge_map) > before:
                    reference_edges += 1

    node_list = [nodes[name] for name in sorted(nodes, key=lambda value: (nodes[value].get("status") != "verified", value))]
    edges = sorted(
        edge_map.values(),
        key=lambda edge: (edge["kind"], edge["source"], edge["target"], str(edge.get("relationId") or "")),
    )
    counts = collections.Counter(node["status"] for node in node_list)
    parent_count = sum(1 for goal in goals if goal.get("parent") in nodes)
    refuted_count = sum(1 for goal in goals if goal.get("refutedBy"))
    return {
        "nodes": node_list,
        "edges": edges,
        "counts": {
            "total": len(node_list),
            "verified": counts.get("verified", 0),
            "pending": counts.get("pending", 0),
            "refuted": max(counts.get("refuted", 0), refuted_count),
            "superseded": counts.get("superseded", 0),
            "relations": len(plan.get("relations", [])),
            "parentEdges": parent_count,
            "edges": len(edges),
            "referenceEdges": reference_edges,
        },
    }


def compact_historical_graph(plan: dict[str, Any]) -> dict[str, Any]:
    goals = [goal for goal in plan.get("goals", []) if isinstance(goal, dict) and goal.get("name")]
    target_name = str(plan.get("targetName") or "erdos307")
    names = {str(goal["name"]) for goal in goals}
    if target_name not in names:
        names.add(target_name)
    nodes: dict[str, dict[str, Any]] = {}
    for goal in goals:
        name = str(goal["name"])
        node: dict[str, Any] = {
            "id": name,
            "label": name,
            "status": classify(goal),
            "parent": goal.get("parent") if goal.get("parent") in names else None,
            "role": goal.get("role"),
            "verifiedAt": goal.get("verifiedAt"),
        }
        if name == target_name:
            node["target"] = True
        nodes[name] = {key: value for key, value in node.items() if value is not None}
    if target_name not in nodes:
        nodes[target_name] = {
            "id": target_name,
            "label": target_name,
            "status": "verified" if plan.get("targetVerified") else "refuted" if plan.get("targetRefuted") else "pending",
            "role": "target",
            "target": True,
        }

    edges: dict[tuple[str, str, str, str], dict[str, Any]] = {}

    def add_edge(source: str, target: str, kind: str, **extra: Any) -> None:
        if not source or not target or source == target or source not in nodes or target not in nodes:
            return
        relation_id = str(extra.get("relationId") or "")
        key = (source, target, kind, relation_id)
        edge = {"source": source, "target": target, "kind": kind}
        edge.update({key_: value for key_, value in extra.items() if value is not None})
        edges[key] = edge

    for goal in goals:
        name = str(goal["name"])
        if goal.get("parent"):
            add_edge(str(goal["parent"]), name, "parent")
        for dependency in goal.get("dependsOn") or []:
            add_edge(str(dependency), name, "dependsOn")
    for relation in plan.get("relations", []):
        if not isinstance(relation, dict):
            continue
        conclusion = str(relation.get("conclusion") or "")
        relation_id = str(relation.get("id") or "")
        for premise in relation.get("premises") or []:
            add_edge(
                str(premise),
                conclusion,
                "relation",
                relationKind=str(relation.get("kind") or "relation"),
                relationId=relation_id,
                relationStatus=relation.get("status"),
                evidenceGoal=relation.get("evidenceGoal"),
            )
        if relation.get("evidenceGoal"):
            add_edge(
                str(relation["evidenceGoal"]),
                conclusion,
                "certificate",
                relationKind=str(relation.get("kind") or "relation"),
                relationId=relation_id,
                relationStatus=relation.get("status"),
            )
    node_list = sorted(nodes.values(), key=lambda node: node["id"])
    counts = collections.Counter(node["status"] for node in node_list)
    return {
        "nodes": node_list,
        "edges": sorted(
            edges.values(),
            key=lambda edge: (edge["kind"], edge["source"], edge["target"], str(edge.get("relationId") or "")),
        ),
        "counts": {
            "total": len(node_list),
            "verified": counts.get("verified", 0),
            "pending": counts.get("pending", 0),
            "refuted": max(counts.get("refuted", 0), sum(1 for goal in goals if goal.get("refutedBy"))),
            "superseded": counts.get("superseded", 0),
            "relations": len(plan.get("relations", [])),
            "edges": len(edges),
        },
    }


def write_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", default=str(ROOT))
    parser.add_argument("--output-dir", default=str(ROOT / "graph"))
    parser.add_argument("--no-reference-edges", action="store_true", help="skip declaration-reference edges from Lean sources")
    args = parser.parse_args()

    repo_root = Path(args.repo_root).resolve()
    output_dir = Path(args.output_dir).resolve()
    plan_path = repo_root / "proofs/current/plan.json"
    manifest_path = repo_root / "proofs/current/manifest.json"
    snapshot_path = repo_root / "data/snapshot.json"
    lineage_path = repo_root / "data/lineage.json"
    frontier_path = repo_root / "proofs/current/frontier.json"
    audit_path = repo_root / "proofs/current/axiom-audit.json"
    plan = read_json(plan_path)
    if not isinstance(plan, dict):
        raise SystemExit(f"Missing or invalid plan: {plan_path}")
    manifest = read_json(manifest_path)
    snapshot = read_json(snapshot_path) or {}
    lineage = read_json(lineage_path) or {}
    frontier = read_json(frontier_path) or {}
    audit = read_json(audit_path) or {}

    graph = build_graph(plan, manifest if isinstance(manifest, dict) else None, repo_root, not args.no_reference_edges)
    target_name = str(plan.get("targetName") or "erdos307")
    target_node = next((node for node in graph["nodes"] if node["id"] == target_name), None)
    current_entry = {
        "id": "current",
        "label": "Current snapshot" + (f" · {snapshot.get('snapshot_id')}" if snapshot.get("snapshot_id") else ""),
        "created_at": plan.get("createdAt"),
        "updated_at": plan.get("updatedAt"),
        "snapshot_id": snapshot.get("snapshot_id"),
        "source_run": snapshot.get("source_run"),
        "loaded_seed": snapshot.get("loaded_seed"),
        "counts": graph["counts"],
        "file": "proof-graph.json",
        "current": True,
    }

    runs: list[dict[str, Any]] = []
    runs_dir = repo_root / "snapshots/runs"
    if runs_dir.is_dir():
        for run_dir in sorted(runs_dir.iterdir()):
            historical_plan = read_json(run_dir / "plan.json")
            if not isinstance(historical_plan, dict):
                continue
            run_id = run_dir.name
            if run_id == current_entry["source_run"]:
                continue
            historical = compact_historical_graph(historical_plan)
            relative_file = f"runs/{run_id}.json"
            write_json(output_dir / relative_file, {
                "id": run_id,
                "created_at": historical_plan.get("createdAt"),
                "updated_at": historical_plan.get("updatedAt"),
                "target": {
                    "name": str(historical_plan.get("targetName") or "erdos307"),
                    "verified": historical_plan.get("targetVerified", False),
                    "refuted": historical_plan.get("targetRefuted", False),
                },
                **historical,
            })
            runs.append({
                "id": run_id,
                "label": run_id.replace("erdos-307-", ""),
                "created_at": historical_plan.get("createdAt"),
                "updated_at": historical_plan.get("updatedAt"),
                "counts": historical["counts"],
                "file": relative_file,
            })
    runs.sort(key=lambda run: (str(run.get("updated_at") or run.get("created_at") or ""), run["id"]))
    runs.append(current_entry)

    frontier_summary = {}
    if isinstance(frontier, dict):
        strategic = ((frontier.get("frontier") or {}).get("strategic") or {})
        frontier_summary = {
            "open_goals": strategic.get("openGoals", []),
            "target_connected": strategic.get("targetConnected", []),
            "negative_routes": [
                {"goal": route.get("goal"), "open": (route.get("frontier") or {}).get("openGoals", [])}
                for route in (frontier.get("frontier") or {}).get("negativeRoutes", [])
                if isinstance(route, dict)
            ],
        }

    output = {
        "schema": 1,
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "repository": REPOSITORY,
        "snapshot": snapshot,
        "lineage": {
            "latest_run": lineage.get("latest_run"),
            "latest_snapshot_id": lineage.get("latest_snapshot_id"),
            "runs": len(lineage.get("runs", [])),
            "seeds": len(lineage.get("seeds", [])),
        },
        "target": {
            "name": target_name,
            "statement": plan.get("target"),
            "approved": plan.get("targetApproved", False),
            "verified": plan.get("targetVerified", False),
            "refuted": plan.get("targetRefuted", False),
            "node": target_node,
        },
        "plan_updated_at": plan.get("updatedAt"),
        "created_at": plan.get("createdAt"),
        "counts": graph["counts"],
        "frontier": frontier_summary,
        "audit": {
            "selected": audit.get("selected"),
            "passed": audit.get("passed"),
            "failed": audit.get("failed"),
            "generated_at": audit.get("generated_at"),
        },
        "nodes": graph["nodes"],
        "edges": graph["edges"],
        "runs": runs,
    }
    output_dir.mkdir(parents=True, exist_ok=True)
    write_json(output_dir / "proof-graph.json", output)
    print(
        f"Wrote {output_dir / 'proof-graph.json'}: "
        f"{graph['counts']['total']} nodes, {graph['counts']['edges']} edges "
        f"({graph['counts']['referenceEdges']} source-reference), {len(runs)} runs"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
