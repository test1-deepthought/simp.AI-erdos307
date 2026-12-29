# Proof artifacts

This directory contains the exact Lean sources recorded as verified in the current Erdős #307 investigation snapshot (20261229T014043Z, extracted 29 December 2026 at 12:40 AEDT).

The snapshot has 1075 verified goals represented by 1075 Lean source files across 1075 current and 0 historical entries.


- `current/verified/` — verified theorem and refutation sources copied from the archive's `verified/` directory. File names use `<goal>-<sha16>.lean`.
- `current/modules/` — module-backed proof sources preserved with the active proof workspace.
- `current/plan.json` — plan snapshot describing goals, statuses, parent links, certified relations, blueprint and strategy history.
- `current/manifest.json` — goal/file/SHA-256 mapping and current versus historical role.
- `current/environment.json` — recorded Lean toolchain, Mathlib revision and environment fingerprint.
- `current/axiom-audit.json` — machine-readable audit produced by `scripts/verify_proofs.py`.

Run `python3 scripts/verify_proofs.py --jobs 4` from the repository root to compile and audit the current sources. Historical entries are skipped by default and can be included with `--include-historical`.

Verification requires Lean 4.37.0-rc1 and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; see `current/environment.json`.
