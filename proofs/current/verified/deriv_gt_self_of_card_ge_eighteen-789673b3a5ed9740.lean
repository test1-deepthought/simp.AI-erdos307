-- assembly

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
theorem deriv_gt_self_of_card_ge_eighteen (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hodd : Odd M) (hcard : 18 ≤ M.primeFactors.card)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  have hcard2 : 2 ≤ M.primeFactors.card := by omega
  have hcard1 : 1 < M.primeFactors.card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard1
  have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hqdvd : q ∣ M := Nat.dvd_of_mem_primeFactors hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hpP hqP).mpr hpq
  have hpq_dvd : p * q ∣ M := hcop.mul_dvd_of_dvd_of_dvd hpdvd hqdvd
  have hge : 6 ≤ p * q := by
    have hp2 : 2 ≤ p := hpP.two_le
    have hq2 : 2 ≤ q := hqP.two_le
    have h3 : 3 ≤ p ∨ 3 ≤ q := by
      by_contra hc
      push_neg at hc
      have hp' : p = 2 := by omega
      have hq' : q = 2 := by omega
      exact hpq (by rw [hp', hq'])
    rcases h3 with h3 | h3 <;> nlinarith
  have hM4 : 4 < M := by
    have hle : p * q ≤ M := Nat.le_of_dvd (by omega) hpq_dvd
    omega
  rw [inv_sum_eq_div M hM hsq, h]
  have hsub : ((2 * M - 4 : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
    have hle : 4 ≤ 2 * M := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [hsub]
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hdiv : (2 * (M : ℚ) - 4) / (M : ℚ) = 2 - 4 / (M : ℚ) := by
    field_simp
  rw [hdiv]
  have h4' : (4 : ℚ) < (M : ℚ) := by exact_mod_cast hM4
  have hlt : (4 : ℚ) / (M : ℚ) < 1 := by
    rw [div_lt_one hMpos]
    exact h4'
  linarith
