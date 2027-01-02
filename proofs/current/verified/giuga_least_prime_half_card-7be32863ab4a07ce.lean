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

theorem giuga_least_prime_half_card (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (2 * M - 4) * r ≤ M.primeFactors.card * M := by
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr0 : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hpr.pos
  have hM0 : (0 : ℚ) < (M : ℚ) := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hS : (∑ q ∈ M.primeFactors, (q : ℚ)⁻¹) = ((2 * M - 4 : ℕ) : ℚ) / (M : ℚ) := by
    rw [inv_sum_eq_div M hM hsq, h]
  have hupper : (∑ q ∈ M.primeFactors, (q : ℚ)⁻¹) ≤ (M.primeFactors.card : ℚ) / (r : ℚ) := by
    have hterm : ∀ q ∈ M.primeFactors, (q : ℚ)⁻¹ ≤ (r : ℚ)⁻¹ := by
      intro q hq
      have hq0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
      exact (inv_le_inv₀ hq0 hr0).mpr (by exact_mod_cast hrmin q hq)
    calc (∑ q ∈ M.primeFactors, (q : ℚ)⁻¹)
        ≤ ∑ _q ∈ M.primeFactors, (r : ℚ)⁻¹ := Finset.sum_le_sum hterm
      _ = (M.primeFactors.card : ℚ) * (r : ℚ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (M.primeFactors.card : ℚ) / (r : ℚ) := by rw [div_eq_mul_inv]
  have hcomb : ((2 * M - 4 : ℕ) : ℚ) / (M : ℚ) ≤ (M.primeFactors.card : ℚ) / (r : ℚ) := by
    rw [← hS]
    exact hupper
  have hleft : ((2 * M - 4 : ℕ) : ℚ) / (M : ℚ) * ((M : ℚ) * (r : ℚ))
      = ((2 * M - 4 : ℕ) : ℚ) * (r : ℚ) := by
    rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hM0)]
  have hright : (M.primeFactors.card : ℚ) / (r : ℚ) * ((M : ℚ) * (r : ℚ))
      = (M.primeFactors.card : ℚ) * (M : ℚ) := by
    rw [mul_comm (M : ℚ) (r : ℚ), ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hr0)]
  have hmul : ((2 * M - 4 : ℕ) : ℚ) * (r : ℚ) ≤ (M.primeFactors.card : ℚ) * (M : ℚ) := by
    have hstep := mul_le_mul_of_nonneg_right hcomb (le_of_lt (mul_pos hM0 hr0))
    rwa [hleft, hright] at hstep
  exact_mod_cast hmul
