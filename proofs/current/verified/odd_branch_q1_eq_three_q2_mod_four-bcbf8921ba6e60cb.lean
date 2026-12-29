theorem odd_branch_q1_eq_three_q2_mod_four (m q1 q2 : ℕ) (hm : 2 ≤ m)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) :
    q2 % 4 = 3 := by
  rw [hq1eq] at hMfac hsplit
  omega
