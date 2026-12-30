theorem odd_branch_q1_eq_three_deriv_mod3 (m q1 q2 : ℕ) (hm : 2 ≤ m)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) :
    (∑ r ∈ m.primeFactors, m / r) % 3 = m % 3 := by
  subst hq1eq
  omega
