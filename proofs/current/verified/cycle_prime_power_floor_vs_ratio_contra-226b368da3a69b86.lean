theorem inv_sum_eq_div_aux2 (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) :
    ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by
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

theorem successor_gt_of_excess (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hexcess : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) : M < N := by
  have h := inv_sum_eq_div_aux2 M hM hsqM
  rw [hMN] at h
  rw [h] at hexcess
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hlt : (1 : ℚ) * (M : ℚ) < (N : ℚ) := (lt_div_iff₀ hMpos).mp hexcess
  have hlt' : (M : ℚ) < (N : ℚ) := by simpa using hlt
  exact_mod_cast hlt'

theorem cycle_prime_power_floor_vs_ratio_contra :
    ¬ (∃ M N r k : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Squarefree M ∧ Squarefree N ∧
      r ∈ N.primeFactors ∧ (∀ q ∈ N.primeFactors, r ≤ q) ∧
      N.primeFactors.card = k ∧ (∑ q ∈ N.primeFactors, N / q) = M ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ M.primeFactors.card ≤ 5 ∧
      (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ ∧
      (7 : ℕ) ^ 5 ≤ N ∧ 5 * N ≤ 4 * M) := by
  rintro ⟨M, N, r, k, hM, hN, hsqM, hsqN, hr, hrmin, hk, hNM, hMN, hMcard, hexcess, h7, hratio⟩
  have hlt : M < N := successor_gt_of_excess M N hM hsqM hMN hexcess
  omega
