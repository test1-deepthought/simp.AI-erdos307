theorem odd_branch_q1_eq_three_q2_ge_1027 (m q1 q2 : ℕ)
    (hgt : 53 < q2) (hmod : q2 % 100 = 27)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) : 1027 ≤ q2 := by
  by_contra hqge
  have hqlt : q2 < 1027 := by omega
  let k := q2 / 100
  have hk : q2 = 100 * k + 27 := by dsimp [k]; omega
  have hk1 : 1 ≤ k := by omega
  have hk9 : k ≤ 9 := by omega
  interval_cases k
  all_goals
    subst q2
    subst q1
    have hm : m = (100 * k + 30) / 2 := by omega
    subst m
    norm_num [Nat.primeFactors] at hsplit