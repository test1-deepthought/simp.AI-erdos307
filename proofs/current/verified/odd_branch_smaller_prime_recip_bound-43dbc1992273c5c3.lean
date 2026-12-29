-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem inv_sum_eq_div (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by
  have hM0 : (M : ℚ) ≠ 0 := by positivity
  have hstep : ∀ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((M / p : ℕ) : ℚ) / M := by
    intro p hp
    have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hpne : (p : ℚ) ≠ 0 := by
      have h := hpP.ne_zero
      exact_mod_cast h
    have hmul : (p : ℚ) * ((M / p : ℕ) : ℚ) = (M : ℚ) := by
      have h := Nat.mul_div_cancel' hpdvd
      exact_mod_cast h
    have h1 : (p : ℚ)⁻¹ * (M : ℚ) = ((M / p : ℕ) : ℚ) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
    rw [eq_div_iff hM0]
    exact h1
  calc ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      = ∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) / M := Finset.sum_congr rfl hstep
    _ = (∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ)) / M := by rw [Finset.sum_div]
    _ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by rw [Nat.cast_sum]
-- simp.AI include end: inv_sum_eq_div

theorem odd_branch_smaller_prime_recip_bound (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    (q1 : ℚ) < 1 + 2 * (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹) := by
  have hlt : q1 < q2 := lt_of_le_of_ne hle hne
  have hq2 : m < q2 := by omega
  have hq1pos : 0 < q1 := by
    by_contra h
    have h0 : q1 = 0 := by omega
    rw [h0, zero_mul] at hsplit
    omega
  have hqm : q1 * m < m + 2 * (∑ r ∈ m.primeFactors, m / r) := by
    have h1 : q1 * m < q1 * q2 := Nat.mul_lt_mul_of_pos_left hq2 hq1pos
    rw [hsplit] at h1
    exact h1
  have hm0 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hcast : (q1 : ℚ) * (m : ℚ)
      < (m : ℚ) + 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) := by
    exact_mod_cast hqm
  have hdiv : (q1 : ℚ)
      < ((m : ℚ) + 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ)) / (m : ℚ) := by
    rw [lt_div_iff₀ hm0]
    simpa [mul_comm] using hcast
  have hsum : ∑ r ∈ m.primeFactors, (r : ℚ)⁻¹
      = ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) / (m : ℚ) :=
    inv_sum_eq_div m (by omega) hsqm
  have hrhs : 1 + 2 * (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹)
      = ((m : ℚ) + 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ)) / (m : ℚ) := by
    rw [hsum]
    have hmne : (m : ℚ) ≠ 0 := ne_of_gt hm0
    field_simp [hmne] <;> ring
  rw [hrhs]
  exact hdiv
