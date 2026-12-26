# Proof artifacts

This directory contains the exact Lean sources recorded as verified in the current Erdős #307 investigation snapshot.

- `current/verified/` — verified theorem and refutation sources copied from the archive's `verified/` directory. File names use `<goal>-<sha16>.lean`.
- `current/modules/` — module-backed proof sources preserved with the active proof workspace.
- `current/plan.json` — plan snapshot describing goals, statuses, parent links, certified relations, blueprint and strategy history.
- `current/environment.json` — recorded Lean toolchain, Mathlib revision and environment fingerprint at snapshot time.

Sources were copied at the published snapshot time and local home-directory paths were replaced with `<home>` or `<workspace>` placeholders where present. Earlier verified sources are represented by the historical plan and frontier snapshots under `../snapshots/`.

Verification requires a local Lean 4.37.0-rc1 project with Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; see `current/environment.json`.
