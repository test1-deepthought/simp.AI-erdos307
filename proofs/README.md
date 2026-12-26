# Proof artifacts

This directory contains the exact Lean sources recorded as verified in the current Erdős #307 investigation snapshot.

The snapshot has 824 verified goals represented by 825 Lean source files: one goal (`cycle_side_congruence_first_order`) has both a current and a historical verified source file. `manifest.json` records the current/historical role and SHA-256 metadata. Run `python3 scripts/verify_proofs.py --jobs 4` from the repository root to compile and audit the current sources.

- `current/verified/` — verified theorem and refutation sources copied from the archive's `verified/` directory. File names use `<goal>-<sha16>.lean`.
- `current/manifest.json` — goal/file/SHA-256 mapping and current versus historical role.
- `current/axiom-audit.json` — machine-readable audit produced by `scripts/verify_proofs.py`.
- `current/modules/` — module-backed proof sources preserved with the active proof workspace.
- `current/plan.json` — plan snapshot describing goals, statuses, parent links, certified relations, blueprint and strategy history.
- `current/environment.json` — recorded Lean toolchain, Mathlib revision and environment fingerprint at snapshot time.

Sources were copied at the published snapshot time and local home-directory paths were replaced with `<home>` or `<workspace>` placeholders where present. Earlier verified sources are represented by the historical plan and frontier snapshots under `../snapshots/`.

Verification requires a local Lean 4.37.0-rc1 project with Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; see `current/environment.json`.
