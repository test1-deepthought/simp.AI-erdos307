import Mathlib

theorem odd_branch_quad_neg (m q1 q2 : ℕ) (hMfac : q1 + q2 = 2 * m) (h3 : 3 * m < q1 * q2) :
    (q1 : ℤ) ^ 2 - 2 * (m : ℤ) * (q1 : ℤ) + 3 * (m : ℤ) < 0 := by
  have h1 : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hMfac
  have h3' : 3 * (m : ℤ) < (q1 : ℤ) * (q2 : ℤ) := by exact_mod_cast h3
  nlinarith [h1, h3']
