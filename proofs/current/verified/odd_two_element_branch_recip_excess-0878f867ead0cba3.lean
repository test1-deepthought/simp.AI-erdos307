theorem odd_two_element_branch_recip_excess (q1 q2 u : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2) (hsum : q1 + q2 = 2 * u)
    (hprod : q1 * q2 = u + 2 * (∑ p ∈ u.primeFactors, u / p)) :
    5 * u ≤ 9 + 2 * (∑ p ∈ u.primeFactors, u / p) := by
  set σ := ∑ p ∈ u.primeFactors, u / p with hσ
  have h1 : 3 ≤ q1 := by
    obtain ⟨k, hk⟩ := hodd1
    have h := hq1.two_le
    omega
  have h2 : 3 ≤ q2 := by
    obtain ⟨k, hk⟩ := hodd2
    have h := hq2.two_le
    omega
  obtain ⟨a, rfl⟩ : ∃ a, q1 = 3 + a := ⟨q1 - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q2 = 3 + b := ⟨q2 - 3, by omega⟩
  have hsum' : 2 * u = 6 + a + b := by omega
  have hkey : u + 2 * σ = 9 + 3 * a + 3 * b + a * b := by
    rw [← hprod]
    ring
  omega
