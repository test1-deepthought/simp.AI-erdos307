-- simp.AI include begin: q2_ge_127_of_mod100_eq_27 sha256=ba104d70f5aa81d6c838df64f542218f3a5b599057618b899ed9a27fb4ea746f
theorem q2_ge_127_of_mod100_eq_27 (q2 : ℕ) (hgt : 53 < q2) (hmod : q2 % 100 = 27) : 127 ≤ q2 := by
  omega
-- simp.AI include end: q2_ge_127_of_mod100_eq_27

-- simp.AI include begin: odd_branch_q1_eq_three_q2_ne_127 sha256=5e0eef6483548a82468b8f40c3f97885fc163ee2495da9cf2fe7f566a9b8e8ce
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
-- simp.AI include end: odd_branch_q1_eq_three_q2_ne_127

theorem odd_branch_q1_eq_three_q2_ge_227 (m q1 q2 : ℕ)
    (hgt : 53 < q2) (hmod : q2 % 100 = 27)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) : 227 ≤ q2 := by
  have hge : 127 ≤ q2 := q2_ge_127_of_mod100_eq_27 q2 hgt hmod
  have hne : q2 ≠ 127 := odd_branch_q1_eq_three_q2_ne_127 m q1 q2 hMfac hsplit hq1eq
  omega
