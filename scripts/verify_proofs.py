#!/usr/bin/env python3
"""Compile published verified Lean sources and audit their axioms.

Usage:
  python3 scripts/verify_proofs.py --jobs 4
  python3 scripts/verify_proofs.py --pattern 'mod8_odd'
  python3 scripts/verify_proofs.py --lake-project ../lean4-sandbox --jobs 2

By default the script verifies every entry with role "current" in
proofs/current/manifest.json, appends an exact #check and #print axioms check
for each declared goal, and writes proofs/current/axiom-audit.json.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def parse_axioms(output: str, declaration: str) -> tuple[list[str] | None, str]:
    match = re.search(rf"'{re.escape(declaration)}' depends on axioms: \[([^\]]*)\]", output)
    if match:
        values = [v.strip() for v in match.group(1).split(",") if v.strip()]
        return values, "depends"
    if re.search(rf"'{re.escape(declaration)}' does not depend on any axioms", output):
        return [], "none"
    return None, "missing"


def verify_one(entry: dict, lake_project: Path, timeout: int) -> dict:
    source_path = ROOT / entry["file"]
    started = time.time()
    try:
        text = source_path.read_text(encoding="utf-8")
        # simp.AI's lean4_exec automatically supplies Mathlib when a submitted
        # source omits it; mirror that behavior for verified archive files.
        if not re.search(r"^\s*import\s+Mathlib\b", text, re.MULTILINE):
            text = "import Mathlib\n\n" + text
        declaration = entry["declaration"]
        suffix = f"\n#check {declaration}\n#print axioms {declaration}\n"
        with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=False) as handle:
            handle.write(text)
            handle.write(suffix)
            temp_path = Path(handle.name)
        try:
            command = ["lake", "env", "lean", str(temp_path)]
            proc = subprocess.run(
                command, cwd=str(lake_project), text=True, capture_output=True, timeout=timeout
            )
        finally:
            temp_path.unlink(missing_ok=True)
        combined = (proc.stdout or "") + (proc.stderr or "")
        axioms, axiom_status = parse_axioms(combined, declaration)
        standard = set(entry.get("standard_axioms", ["propext", "Classical.choice", "Quot.sound"]))
        allowed = axioms is not None and all(a in standard for a in axioms)
        ok = proc.returncode == 0 and allowed
        error = ""
        if proc.returncode != 0:
            error = combined[-1200:]
        elif not allowed:
            error = f"Axiom audit rejected: {axioms if axioms is not None else 'no #print axioms output'}"
        return {
            "goal": entry["goal"],
            "file": entry["file"],
            "status": "verified" if ok else "failed",
            "axioms": axioms,
            "axiom_audit": axiom_status,
            "exit_code": proc.returncode,
            "duration_seconds": round(time.time() - started, 3),
            **({"error": error} if error else {}),
        }
    except Exception as exc:
        return {
            "goal": entry.get("goal", "?"),
            "file": entry.get("file", "?"),
            "status": "failed",
            "axioms": None,
            "axiom_audit": "error",
            "exit_code": None,
            "duration_seconds": round(time.time() - started, 3),
            "error": str(exc),
        }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, help="parallel Lean processes (default: 2)")
    parser.add_argument("--pattern", default="", help="optional regex on goal name or file path")
    parser.add_argument("--include-historical", action="store_true", help="also verify historical source files")
    parser.add_argument("--lake-project", default=str(ROOT), help="directory containing the pinned Lean project")
    parser.add_argument("--audit-output", default=str(ROOT / "proofs/current/axiom-audit.json"))
    parser.add_argument("--timeout", type=int, default=600, help="per-file timeout in seconds")
    args = parser.parse_args()

    manifest_path = ROOT / "proofs/current/manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    standard = manifest.get("standard_axioms", ["propext", "Classical.choice", "Quot.sound"])
    pattern = re.compile(args.pattern, re.I) if args.pattern else None
    entries = []
    for entry in manifest.get("entries", []):
        if entry.get("role") != "current" and not args.include_historical:
            continue
        if pattern and not (pattern.search(entry.get("goal", "")) or pattern.search(entry.get("file", ""))):
            continue
        copied = dict(entry)
        copied["standard_axioms"] = standard
        entries.append(copied)

    lake_project = Path(args.lake_project).expanduser().resolve()
    if not (lake_project / "lakefile.toml").exists():
        print(f"Error: no lakefile.toml in Lean project {lake_project}", file=sys.stderr)
        return 2
    if not entries:
        print("No manifest entries selected.")
        return 0

    print(f"Verifying {len(entries)} published Lean source(s) using {lake_project} with {args.jobs} job(s)...")
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        futures = [pool.submit(verify_one, entry, lake_project, args.timeout) for entry in entries]
        for future in concurrent.futures.as_completed(futures):
            result = future.result()
            results.append(result)
            mark = "OK" if result["status"] == "verified" else "FAIL"
            print(f"[{mark}] {result['goal']} ({result['duration_seconds']}s)")
    results.sort(key=lambda item: item["goal"])
    passed = sum(1 for item in results if item["status"] == "verified")
    failed = len(results) - passed
    audit = {
        "schema": 1,
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "manifest_snapshot_updated_at": manifest.get("snapshot_updated_at"),
        "standard_axioms": standard,
        "selected": len(results),
        "passed": passed,
        "failed": failed,
        "results": results,
    }
    output = Path(args.audit_output)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(audit, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Passed {passed}/{len(results)}; audit written to {output}")
    if failed:
        for item in results:
            if item["status"] != "verified":
                print(f"\nFailure: {item['goal']}\n{item.get('error', '')}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
