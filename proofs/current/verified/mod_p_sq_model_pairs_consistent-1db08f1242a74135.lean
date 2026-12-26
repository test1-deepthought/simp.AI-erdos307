import Mathlib

theorem mod_p_sq_model_pairs_consistent : (5 * 31) % 25 = 30 % 25 ∧ (2 * 31) % 4 = 30 % 4 ∧ (3 * 31) % 9 = 30 % 9 ∧ (2 * 247) % 4 = 210 % 4 ∧ (3 * 247) % 9 = 210 % 9 ∧ (5 * 247) % 25 = 210 % 25 ∧ (7 * 247) % 49 = 210 % 49 := by
  decide
