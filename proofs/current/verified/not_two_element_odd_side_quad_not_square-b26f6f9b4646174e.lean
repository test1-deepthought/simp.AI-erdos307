import Mathlib

theorem not_two_element_odd_side_quad_not_square :
    ¬ (∀ q1 q2 s : ℕ, Nat.Prime q1 → Nat.Prime q2 → Odd q1 → Odd q2 → q1 ≠ q2 →
      (q1 + q2) ^ 2 = 4 * (q1 * q2) + s ^ 2 → s = 0) := by
  intro h
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hval : (3 + 5 : ℕ) ^ 2 = 4 * (3 * 5) + 2 ^ 2 := by decide
  have h0 : (2 : ℕ) = 0 := h 3 5 2 h3 h5 (by decide) (by decide) (by decide) hval
  exact absurd h0 (by decide)
