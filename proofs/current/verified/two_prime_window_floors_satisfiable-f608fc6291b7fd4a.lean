import Mathlib

theorem two_prime_window_floors_satisfiable : ∃ p r s : ℕ, 7 ≤ r ∧ r < s ∧ r ^ 15 ≤ 30 * p ∧ r * s ^ 14 + s ≤ 30 * p ∧ 1072030018374 ≤ p ∧ 7 ^ 16 ≤ 31 * p + 30 := by
  refine ⟨11 ^ 15, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
