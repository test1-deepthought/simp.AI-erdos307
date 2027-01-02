theorem odd_branch_q1_eq_three_q2_ne_127 (m q1 q2 : ℕ)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) : q2 ≠ 127 := by
  intro hq2
  subst q1
  subst q2
  have hm : m = 65 := by omega
  subst m
  norm_num [Nat.primeFactors] at hsplit