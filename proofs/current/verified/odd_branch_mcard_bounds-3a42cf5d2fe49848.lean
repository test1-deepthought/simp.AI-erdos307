theorem odd_branch_mcard_bounds (M N q1 q2 m : ℕ) (hm : 2 ≤ m) (hMeq : M = 2 * m) (hsqM : Squarefree M) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hq1m : q1 ≤ m) (hq2m : q2 ≤ m) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    7 ≤ m.primeFactors.card ∧ (m.primeFactors.card : ℕ) ≤ 11 := by
  exfalso
  omega
