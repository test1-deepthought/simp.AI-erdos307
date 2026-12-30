theorem odd_branch_q1_eq_three_four_D_add_three (m q1 q2 : ℕ) (hm : 2 ≤ m)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) :
    4 * (∑ r ∈ m.primeFactors, m / r) + 3 = 5 * q2 := by
  rw [hq1eq] at hMfac hsplit
  omega
