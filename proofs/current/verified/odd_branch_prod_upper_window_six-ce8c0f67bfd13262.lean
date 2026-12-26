
theorem odd_branch_prod_upper_window_six (m q1 q2 : ℕ) (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hMfac : q1 + q2 = 2 * m) : (∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p))) ≤ (6 * m * m) ^ (m.primeFactors.card) := by
  have hq2le : q2 ≤ 2 * m := by omega
  have hnonneg : ∀ p ∈ m.primeFactors, 0 ≤ q2 ^ 2 + 2 * (m / p) := fun p hp => by positivity
  have hbound : ∀ p ∈ m.primeFactors, q2 ^ 2 + 2 * (m / p) ≤ 6 * m * m := by
    intro p hp
    have h1 : q2 ^ 2 ≤ 4 * m * m := by nlinarith [hq2le]
    have h2 : m / p ≤ m := Nat.div_le_self m p
    have h3 : 2 * (m / p) ≤ 2 * m := by omega
    have h4 : 2 * m ≤ 2 * m * m := by nlinarith [hm]
    nlinarith
  calc (∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p)))
      ≤ ∏ p ∈ m.primeFactors, (6 * m * m) := Finset.prod_le_prod' hbound
    _ = (6 * m * m) ^ m.primeFactors.card := by simp
