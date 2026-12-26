import Mathlib

theorem odd_branch_m_sq_minus_le (m q1 q2 : ℕ) (hMeq : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) : 2 * (∑ s ∈ m.primeFactors, m / s) ≤ m ^ 2 - m := by
  have hprod : q1 * q2 ≤ m ^ 2 := by
    nlinarith [hMeq, sq_nonneg ((q1 : ℤ) - (q2 : ℤ))]
  have h2 : 2 * (∑ s ∈ m.primeFactors, m / s) = q1 * q2 - m := by omega
  rw [h2]
  omega
