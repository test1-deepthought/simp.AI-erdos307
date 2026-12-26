
theorem odd_branch_sq_window (m q1 q2 : ℕ) (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : 3 ≤ q1 ∧ 2 * (∑ r ∈ m.primeFactors, m / r) < m * m := by
  have h3 : 3 ≤ q1 := by
    have h2 := hq1.two_le
    have hne2 : q1 ≠ 2 := by
      intro h
      rw [h] at hodd1
      obtain ⟨k, hk⟩ := hodd1
      omega
    omega
  have hsq : q1 * q2 ≤ m * m := by
    have hZ : 4 * ((q1 : ℤ) * (q2 : ℤ)) ≤ ((q1 : ℤ) + (q2 : ℤ)) ^ 2 := by
      nlinarith [sq_nonneg ((q1 : ℤ) - (q2 : ℤ))]
    have hsum : ((q1 : ℤ) + (q2 : ℤ)) = 2 * (m : ℤ) := by exact_mod_cast hMfac
    rw [hsum] at hZ
    have hZ2 : (q1 : ℤ) * (q2 : ℤ) ≤ (m : ℤ) * (m : ℤ) := by linarith [hZ]
    exact_mod_cast hZ2
  have hlt : 2 * (∑ r ∈ m.primeFactors, m / r) < 2 * (∑ r ∈ m.primeFactors, m / r) + m := by
    have : 0 < m := by omega
    omega
  have hle : 2 * (∑ r ∈ m.primeFactors, m / r) + m ≤ m * m := by
    have := hsplit
    have : m + 2 * (∑ r ∈ m.primeFactors, m / r) ≤ m * m := by
      calc m + 2 * (∑ r ∈ m.primeFactors, m / r) = q1 * q2 := hsplit.symm
        _ ≤ m * m := hsq
    omega
  exact ⟨h3, lt_of_lt_of_le hlt hle⟩
