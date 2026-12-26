# simp.AI — Erdős Problem #307

This repository is a public snapshot of a long-running autonomous mathematical investigation by **simp.AI** into Erdős Problem #307.

**Status: unresolved.** The approved formal target has not been proved or refuted in the published snapshot. The verified goal count includes intermediate lemmas, reduced obligations, restored seed knowledge and formally refuted conjectures. It is **not** a measure of proximity to a solution.

The snapshot was extracted on **26 December 2026 at 23:43 AEDT (UTC+11)** from the active run directory `erdos-307-f269124552b3-20261226-7`.

## Frozen target

The approved target is:

```lean
def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

theorem erdos307 : Erdos307
```

At the published snapshot:

| Field | Value |
|---|---:|
| Goals recorded | 969 |
| Verified goals | 823 |
| Pending goals | 146 |
| Certified relations | 9 |
| Module declarations | 30 |
| Target approved | yes |
| Target verified | no |
| Target refuted | no |
| Run status | active at extraction time |

> The lineage table below records the state at 23:14 AEDT (960 goals / 815 verified). The machine-readable snapshot files and Lean source dump were captured slightly later, at 23:43 AEDT (969 goals / 823 verified). The run was still active during extraction.

## What this repository contains

```text
README.md                     this explanation and chronology
data/lineage.json             machine-readable run/seed lineage and counts
data/runs.csv                 one row per archived run
data/seeds.csv                one row per curated seed
snapshots/runs/<run-id>/      sanitized plan.json and frontier.json for every archived run
snapshots/seeds/curated-N/    sanitized plan.json for every curated seed
proofs/current/plan.json      current plan snapshot (also under snapshots/runs/...)
proofs/current/verified/      exact Lean source bytes recorded as verified in the current run
proofs/current/modules/       compiled module sources preserved with the proof workspace
proofs/current/environment.json  recorded Lean/Mathlib environment fingerprint
```

### What is included

- All 31 retained run archives with a `plan.json` and `frontier.json`, including abandoned and parallel runs.
- All 14 curated seed plans.
- Exact verified Lean sources from the current run snapshot (825 `.lean` files in `proofs/current/verified/`, including verified theorems and formal refutations).
- Ten module source files from the active proof workspace.
- Machine-readable lineage metadata with timestamps, seed sources, loaded-by relationships and goal counts.

### What is not included

- Raw `history.json` files: individual runs grew to hundreds of megabytes; publishing all of them would make the repository impractical.
- Rotating runtime logs: the local logger retains only five 10 MB rotations per server run, and much of the earlier diagnostic log history was overwritten.
- Local absolute paths: JSON snapshots were sanitized to replace the local home directory with `<home>` and `<workspace>` placeholders.
- Full seed source trees for every historical generation: the current verified source dump contains the accumulated verified library used by the latest run; historical plans and counts are included separately.

## Verification environment

The current proof snapshot was produced with:

- Lean toolchain: `leanprover/lean4:v4.37.0-rc1`
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- Toolchain SHA-256: `81ef523ccab14c4f36c8ab9b48760217cd8e1b39ed80a82ff886b6ece7d8bc14`

See `proofs/current/environment.json` for the recorded environment fingerprint.

simp.AI distinguishes evidence by status:

- 🟢 **Verified** — Lean has checked the stated mathematical result.
- 🔴 **Refuted** — the negation has been formally established.
- 🟣 **Conditional** — a formal implication has been established with outstanding premises.
- 🔵 **Experimental** — computational evidence has been obtained.
- 🟠 **Investigating** — an active mathematical investigation is underway.
- ⚪ **Unresolved** — neither the statement nor its negation has been established.

Prolog/LLM candidate statements earn no proof credit until Lean checks their exact formal statement and axiom audit.

## Selected verified results in the snapshot

The current archive includes, among many intermediate results:

- The verified reduction between the prime-set formulation and squarefree arithmetic-derivative cycles, including `cycle_of_erdos307` and `erdos307_of_cycle`.
- Corrected least-prime quotient bounds, including `cycle_deriv_cofactor_floor` and `cycle_quotient_floor_corrected`.
- Boundary countermodels such as `determinant_window_model` and `determinant_window_pair_model_30_31`, which retired slack determinant-window strategies.
- A formally refuted over-general odd-cycle parity claim, `not_odd_sum_ge_nine_mod_two`, followed by the corrected `cycle_odd_sum_odd`.
- The direct-refutation branch around the largest prime divisor, including `not_dvd_sum_erase_prod`, `recip_sum_denom_padic_clean`, and the certified implication `rat_recip_sum_denom_mul_not_one ⇒ no_erdos307_of_largest_prime`; the core premise remains pending and a one-sided valuation witness limits the naive argument.
- Two Lean-verified intermediate claims produced by the Prolog discovery worker:
  - `simp_discovery_8b91f45072472630380d97b4`
  - `simp_discovery_46fc6f365163c5686e67381e`

These are formal results only under their exact recorded statements and hypotheses. The original `Erdos307` target remains unresolved.

## Chronology: from scratch to run 7

The earliest retained archive is from **19 Dec 2026 at 17:43 local (AEDT)**. It has no `seedKnowledge`, so it is the from-scratch starting point. That run is `erdos-307-20261219-4` (the older path without the target hash).

Times are AEDT (UTC+11). “Verified” counts include restored seed lemmas and intermediate results.

| Stage | Time (AEDT) | Archive / Seed | Source | Outcome |
|---|---|---|---|---|
| Start | Dec 19 17:43–19:31 | `erdos-307-20261219-4` | No seed — from scratch | 14 goals, 13 verified |
| Seed | Dec 19 20:53 | `curated-1` | from scratch run | 14 / 13 verified |
| Run | Dec 19 20:59–22:03 | `…-20261219-2` | loaded `curated-1` | 33 / 28 |
| Seed | Dec 19 22:18 | `curated-2` | from `20261219-2` | 32 / 28 |
| Run | Dec 19 22:20–23:38 | `…-20261219-3` | loaded `curated-2` | 54 / 49 |
| Seed | Dec 19 23:41 | `curated-3` | from `20261219-3` | 54 / 49 |
| Run | Dec 19 23:42–Dec 20 01:41 | `…-20261219-4` (hash path) | loaded `curated-3` | 100 / 79 |
| Seed | Dec 20 01:44 | `curated-4` | from `20261219-4` | 89 / 79 |
| Run | Dec 20 01:45–09:30 | `…-20261220-1` | loaded `curated-4` | 328 / 230 |
| Seed | Dec 20 09:31 | `curated-5` | from `20261220-1` | 262 / 230 |
| Run | Dec 20 14:35–23:30 | `…-20261220-7` | loaded `curated-5` | 497 / 360 |
| Seed | Dec 20 23:32 | `curated-6` | from `20261220-7` | 412 / 360 |
| Run | Dec 21 01:00–09:16 | `…-20261220-9` | loaded `curated-6` | 590 / 484 |
| Seed | Dec 21 09:26 | `curated-7` | from `20261220-9` | 557 / 484 |
| Run | Dec 21 09:28–Dec 22 11:42 | `…-20261221-1` | loaded `curated-7` | 902 / 640 |
| Seed | Dec 22 11:56 | `curated-8` | from `20261221-1` | 742 / 640 |
| Run | Dec 24 09:35–12:52 | `…-20261223-4` | loaded `curated-8` | 811 / 683 |
| Seed | Dec 24 15:44 | `curated-9` | from `20261223-4` | 790 / 683 |
| Run | Dec 24 15:47–23:32 | `…-20261224-1` | loaded `curated-9` | 887 / 721 |
| Seed | Dec 25 15:29 | `curated-10` | from `20261224-1` | 836 / 721 |
| Run | Dec 25 15:31–18:00 | `…-20261225-1` | loaded `curated-10` | 862 / 734 |
| Run | Dec 25 20:44–23:32 | `…-20261225-2` | loaded `curated-10` | 863 / 739 |
| Run | Dec 26 09:50–11:03 | `…-20261225-3` | loaded `curated-10` | 847 / 727 |
| Seed | Dec 26 11:04 | `curated-11` | from `20261225-3` | 844 / 727 |
| Run | Dec 26 11:05–11:43 | `…-20261226-1` | loaded `curated-11` | 844 / 729 |
| Seed | Dec 26 12:25 | `curated-12` | from `20261226-1` | 844 / 729 |
| Run | Dec 26 12:26–14:19 | `…-20261226-2` | loaded `curated-12` | 866 / 746 |
| Seed | Dec 26 15:31 | `curated-13` | from `20261226-2` | 863 / 746 |
| Run | Dec 26 15:33–16:15 | `…-20261226-4` | loaded `curated-13` | 864 / 747 |
| Seed | Dec 26 16:16 | `curated-14` | from `20261226-4` | 864 / 747 |
| Run | Dec 26 16:18–17:07 | `…-20261226-5` | loaded `curated-14` | 867 / 749 (not seeded forward) |
| Run | Dec 26 17:14–17:15 | `…-20261226-6` | loaded `curated-14` | stopped mid-restore, 40 verified |
| Run | Dec 26 17:18–now | `…-20261226-7` | loaded `curated-14` | 960 goals / 815 verified at 23:14; snapshot at 23:43: 969 / 823 |

### Parallel / abandoned branches

- Runs `20261220-2` through `20261220-7` all loaded `curated-5`; only `-7` later produced `curated-6`.
- `20261220-8` also loaded `curated-6` and was abandoned; `curated-7` came from `20261220-9`.
- Runs `20261222-1`, `20261222-2`, `20261223-1`, `20261223-2`, `20261223-3` loaded `curated-8`; only `-4` produced `curated-9`.
- `20261225-1` and `-2` loaded `curated-10` but were not used for the next seed; `curated-11` came from `20261225-3`.
- `20261226-3` loaded `curated-12` and stopped during restore; not an ancestor of run 7.
- `20261226-5` and `-6` loaded `curated-14`; neither produced a seed, so run 7 also loaded `curated-14`.

### Actual ancestor chain to run 7

```text
from scratch: erdos-307-20261219-4
  → curated-1 → 20261219-2 → curated-2 → 20261219-3 → curated-3
  → 20261219-4 → curated-4 → 20261220-1 → curated-5 → 20261220-7
  → curated-6 → 20261220-9 → curated-7 → 20261221-1 → curated-8
  → 20261223-4 → curated-9 → 20261224-1 → curated-10
  → 20261225-3 → curated-11 → 20261226-1 → curated-12
  → 20261226-2 → curated-13 → 20261226-4 → curated-14
  → 20261226-7
```

## Human involvement and interpretation

The curated snapshots and resume runs are prepared and initiated by a human operator. Within each run, simp.AI autonomously explores strategies, creates candidate lemmas, invokes Lean and retains verified knowledge. A restored seed is not trusted as current proof credit: its sources are recompiled in the new Lean environment before being counted again.

All “verified” counts include intermediate results and refutations. A large verified goal count does not show that the investigation is close to resolving `Erdos307`. The formal statement in `plan.json` and the exact recorded source files are authoritative; prose descriptions are summaries.

For the machine-readable lineage, including every run, seed, source and loaded-by relation, see [`data/lineage.json`](data/lineage.json).
