theorem odd_branch_prime_dvd_recip_sum_product (m q1 q2 : ℕ) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2) (p : ℕ) (hp : p ∈ m.primeFactors) : p ∣ q1 ^ 2 + 2 * (∑ r ∈ m.primeFactors, m / r) → p ≤ q1 ^ 2 + 2 * (∑ r ∈ m.primeFactors, m / r) := by
  intro h
  obtain ⟨c, hc⟩ := h
  have hq1two : 2 ≤ q1 := hq1.two_le
  have hApos : 0 < q1 ^ 2 + 2 * (∑ r ∈ m.primeFactors, m / r) := by
    have hsq : 0 < q1 ^ 2 := by nlinarith
    have hle : q1 ^ 2 ≤ q1 ^ 2 + 2 * (∑ r ∈ m.primeFactors, m / r) := Nat.le_add_right _ _
    exact lt_of_lt_of_le hsq hle
  have hcpos : 0 < c := by
    by_contra hneg
    have hc0 : c = 0 := by omega
    subst hc0
    rw [Nat.mul_zero] at hc
    omega
  have h1 : 1 ≤ c := hcpos
  calc p = p * 1 := (Nat.mul_one p).symm
    _ ≤ p * c := Nat.mul_le_mul_left p h1
    _ = q1 ^ 2 + 2 * (∑ r ∈ m.primeFactors, m / r) := hc.symm
