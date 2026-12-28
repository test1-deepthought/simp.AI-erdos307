# Interactive proof graph

The public proof graph is generated from the current snapshot in this repository
by `scripts/build_proof_graph.py`.

It contains:

- verified, pending, refuted and superseded goals from `proofs/current/plan.json`
- parent, `dependsOn`, certified relation and certificate edges
- approximate declaration-reference edges extracted from the published Lean sources
- source file and SHA-256 metadata from `proofs/current/manifest.json`
- the frozen target, open frontier and verification audit summary
- historical run graphs built from `snapshots/runs/*/plan.json`

The viewer is a static page in `graph/index.html`; generated data files
(`proof-graph.json` and `runs/`) are built during the workflow and are not
committed. The workflow deploys the `graph/` directory to GitHub Pages.

The page offers two views over the same snapshot data:

- **Proof view** — the default target-centered layered layout, with refuted and
  superseded goals hidden by default so open obligations stand out.
- **Force overview** — the force-directed overview of the full archive,
  including all statuses and optional approximate source-reference edges.

Add a graph or verification change and run locally with:

```bash
python3 scripts/build_proof_graph.py --output-dir graph
python3 -m http.server 8765 --directory graph
```

Open `http://127.0.0.1:8765/`.
