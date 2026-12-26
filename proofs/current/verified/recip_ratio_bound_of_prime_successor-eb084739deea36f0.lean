-- source for recip_ratio_bound_of_prime_successor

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

theorem recip_ratio_bound_of_prime_successor : ∀ M : ℕ, 2 ≤ M → Squarefree M → (1 : ℚ) < (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) → Nat.Coprime M (∑ p ∈ M.primeFactors, M / p) → Nat.Prime (∑ p ∈ M.primeFactors, M / p) → (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, (q : ℚ)⁻¹) < 1 := by
  intro M hM hsq hexc hcop hNp
  have hpf : (∑ p ∈ M.primeFactors, M / p).primeFactors = {(∑ p ∈ M.primeFactors, M / p)} :=
    hNp.primeFactors
  have hSN : (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, (q : ℚ)⁻¹)
      = (((∑ p ∈ M.primeFactors, M / p : ℕ)) : ℚ)⁻¹ := by
    rw [hpf, Finset.sum_singleton]
  rw [hSN]
  have hS := inv_sum_eq_div M hM hsq
  have hNne : (((∑ p ∈ M.primeFactors, M / p : ℕ)) : ℚ) ≠ 0 := by
    exact_mod_cast hNp.ne_zero
  have hMne : (M : ℚ) ≠ 0 := by positivity
  have hMpos : (0 : ℚ) < (M : ℚ) := by positivity
  have hMgt : (1 : ℚ) < (M : ℚ) := by
    have h2 : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    linarith
  rw [hS]
  have hstep : ((((∑ p ∈ M.primeFactors, M / p : ℕ)) : ℚ) / (M : ℚ)) * ((((∑ p ∈ M.primeFactors, M / p : ℕ)) : ℚ)⁻¹)
      = 1 / (M : ℚ) := by
    field_simp
  rw [hstep, div_lt_one hMpos]
  exact hMgt
