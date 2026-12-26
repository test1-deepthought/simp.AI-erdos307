import Mathlib

theorem not_cycle_235p_residue_r13_six : ¬ ∀ p : ℕ, 13 ∣ 930 * p + 900 → p % 13 = 6 := by
  intro h
  have hdvd : (13 : ℕ) ∣ 930 * 7 + 900 := by decide
  have hmod := h 7 hdvd
  exact absurd hmod (by decide)
