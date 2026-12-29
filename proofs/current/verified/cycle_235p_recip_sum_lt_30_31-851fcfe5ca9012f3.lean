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

theorem cycle_235p_recip_sum_lt_30_31 (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ < 30 / 31 := by
  have hN2 : 2 ≤ N := by omega
  rw [inv_sum_eq_div N hN2 hsq, hderiv]
  have hcast : ((30 * p : ℕ) : ℚ) = 30 * (p : ℚ) := by push_cast; ring
  rw [hcast]
  have hNq : (N : ℚ) = 31 * (p : ℚ) + 30 := by rw [hN]; push_cast; ring
  rw [hNq]
  have hdiff : (30 : ℚ) / 31 - (30 * (p : ℚ)) / (31 * (p : ℚ) + 30)
      = 900 / (31 * (31 * (p : ℚ) + 30)) := by
    have h1 : (31 : ℚ) * (p : ℚ) + 30 ≠ 0 := by positivity
    have h2 : (31 : ℚ) ≠ 0 := by norm_num
    field_simp
    ring
  have hX : (30 * (p : ℚ)) / (31 * (p : ℚ) + 30)
      = 30 / 31 - 900 / (31 * (31 * (p : ℚ) + 30)) := by linarith [hdiff]
  rw [hX]
  have hpos : (0 : ℚ) < 900 / (31 * (31 * (p : ℚ) + 30)) := by positivity
  linarith
