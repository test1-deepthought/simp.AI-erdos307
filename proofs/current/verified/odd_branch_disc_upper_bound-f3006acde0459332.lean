import Mathlib
theorem odd_branch_disc_upper_bound (m q1 q2 D : ℕ)
    (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * D) (hq1m : q1 ≤ m) :
    2 * D + m ≤ m * m := by
  have hq2 : q2 = 2 * m - q1 := by omega
  subst hq2
  have h : 2 * D + m = q1 * (2 * m - q1) := by omega
  have hb : q1 * (2 * m - q1) ≤ m * m := by
    nlinarith [sq_nonneg ((m : ℤ) - q1)]
  omega
