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

theorem s1030_recip_sum_identity (s : ℕ) (hsq : Squarefree s) (hs2 : 2 ≤ s)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    10 * (s : ℚ) * (∑ p ∈ s.primeFactors, (p : ℚ)⁻¹) = 23 * s - 9 := by
  have hD := inv_sum_eq_div s hs2 hsq
  have hsne : (s : ℚ) ≠ 0 := by
    have : s ≠ 0 := by omega
    exact_mod_cast this
  have hsmul : (s : ℚ) * (∑ p ∈ s.primeFactors, (p : ℚ)⁻¹)
      = ((∑ p ∈ s.primeFactors, s / p : ℕ) : ℚ) := by
    rw [hD]
    field_simp
  have h10 : 10 * (∑ p ∈ s.primeFactors, s / p : ℕ) = 23 * s - 9 := by omega
  have hcast : ((10 * (∑ p ∈ s.primeFactors, s / p : ℕ) : ℕ) : ℚ)
      = 23 * (s : ℚ) - 9 := by
    rw [h10]
    rw [Nat.cast_sub (by omega : 9 ≤ 23 * s)]
    push_cast
    ring
  rw [mul_assoc, hsmul, ← hcast]
  push_cast
  ring
