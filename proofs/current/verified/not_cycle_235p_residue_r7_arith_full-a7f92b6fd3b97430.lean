import Mathlib

/-- Refutation of `cycle_235p_residue_r7_arith`: the witness `p = 11` satisfies
`7 ∣ 930 * 11 + 900` but `11 % 7 = 4 ≠ 3`. -/
theorem not_cycle_235p_residue_r7_arith_full :
    ¬ ∀ p : ℕ, 7 ∣ 930 * p + 900 → p % 7 = 3 := by
  intro h
  have hdvd : (7 : ℕ) ∣ 930 * 11 + 900 := by decide
  have hmod := h 11 hdvd
  exact absurd hmod (by decide)
