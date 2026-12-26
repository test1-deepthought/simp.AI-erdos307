import Mathlib

-- simp.AI include begin: recip_sum_eq_div_of_cycle sha256=464113b1134c04baf01e071b944bd159367b6647dce26c459b484cd9bf4558a6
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

theorem recip_sum_eq_div_of_cycle (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hM' : Squarefree M) (hN' : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M ∧
    (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / N ∧
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = 1 := by
  have h1 : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    rw [inv_sum_eq_div M hM hM', hMN]
  have h2 : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / N := by
    rw [inv_sum_eq_div N hN hN', hNM]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hM0 : (M : ℚ) ≠ 0 := by
    have hpos : 0 < M := by omega
    exact_mod_cast hpos.ne'
  have hN0 : (N : ℚ) ≠ 0 := by
    have hpos : 0 < N := by omega
    exact_mod_cast hpos.ne'
  field_simp
-- simp.AI include end: recip_sum_eq_div_of_cycle

-- simp.AI include begin: sum_inv_le_least_prime_envelope sha256=315b2d92f90e677314316b5fa12689e156abc6e198502bda176a06132c10e1dd
theorem sum_inv_le_least_prime_envelope (N r k : ℕ) (hsq : Squarefree N)
    (hr : r ∈ N.primeFactors) (hmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hk : N.primeFactors.card = k) :
    (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) ≤ 1 / (r : ℚ) + ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by
  have hcardT : (N.primeFactors.erase r).card = k - 1 := by
    rw [Finset.card_erase_of_mem hr, hk]
  have hbound : ∀ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹ ≤ 1 / ((r : ℚ) + 1) := by
    intro q hq
    rw [Finset.mem_erase] at hq
    have h1 : r ≤ q := hmin q hq.2
    have h2 : r ≠ q := fun h => hq.1 h.symm
    have h3 : r + 1 ≤ q := by omega
    have h4 : (r : ℚ) + 1 ≤ (q : ℚ) := by exact_mod_cast h3
    have h5 : (0 : ℚ) < (r : ℚ) + 1 := by positivity
    have h6 : (↑q)⁻¹ ≤ ((r : ℚ) + 1)⁻¹ := inv_anti₀ h5 h4
    simpa using h6
  have hsplit : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = (r : ℚ)⁻¹ + ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹ := by
    rw [← Finset.add_sum_erase N.primeFactors (fun q : ℕ => (q : ℚ)⁻¹) hr]
  rw [hsplit]
  have hsum : ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹
      ≤ ∑ _q ∈ N.primeFactors.erase r, (1 / ((r : ℚ) + 1)) := by
    refine Finset.sum_le_sum ?_
    intro q hq
    exact hbound q hq
  have hval : ∑ _q ∈ N.primeFactors.erase r, (1 / ((r : ℚ) + 1))
      = ((k - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) := by
    rw [Finset.sum_const, hcardT, nsmul_eq_mul]
    field_simp
  rw [hval] at hsum
  have h1 : (r : ℚ)⁻¹ = 1 / (r : ℚ) := by ring
  rw [h1]
  linarith
-- simp.AI include end: sum_inv_le_least_prime_envelope


theorem two_sided_least_prime_envelope (M N r t : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (ht : t ∈ M.primeFactors) (htmin : ∀ p ∈ M.primeFactors, t ≤ p) : (1 / (r : ℚ) + (N.primeFactors.card - 1 : ℚ) / (r + 1)) * (1 / (t : ℚ) + (M.primeFactors.card - 1 : ℚ) / (t + 1)) ≥ 1 := by
  obtain ⟨hSm, hSn, hprod⟩ := recip_sum_eq_div_of_cycle M N hM hN hsqM hsqN hMN hNM
  have hEnvM : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
      ≤ 1 / (t : ℚ) + ((M.primeFactors.card - 1 : ℕ) : ℚ) / ((t : ℚ) + 1) :=
    sum_inv_le_least_prime_envelope M t M.primeFactors.card hsqM ht htmin rfl
  have hEnvN : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      ≤ 1 / (r : ℚ) + ((N.primeFactors.card - 1 : ℕ) : ℚ) / ((r : ℚ) + 1) :=
    sum_inv_le_least_prime_envelope N r N.primeFactors.card hsqN hr hrmin rfl
  have hnonnegN : 0 ≤ ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
    refine Finset.sum_nonneg ?_
    intro q hq
    have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    positivity
  have henvM_nonneg : 0 ≤ 1 / (t : ℚ) + ((M.primeFactors.card - 1 : ℕ) : ℚ) / ((t : ℚ) + 1) := by positivity
  have hProdLe : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      ≤ (1 / (t : ℚ) + ((M.primeFactors.card - 1 : ℕ) : ℚ) / ((t : ℚ) + 1))
        * (1 / (r : ℚ) + ((N.primeFactors.card - 1 : ℕ) : ℚ) / ((r : ℚ) + 1)) :=
    mul_le_mul hEnvM hEnvN hnonnegN henvM_nonneg
  rw [hprod] at hProdLe
  have hcastM : ((M.primeFactors.card - 1 : ℕ) : ℚ) = (M.primeFactors.card : ℚ) - 1 := by
    have hpos : 1 ≤ M.primeFactors.card := by
      have := Finset.card_pos.mpr ⟨t, ht⟩
      omega
    rw [Nat.cast_sub hpos]
    norm_num
  have hcastN : ((N.primeFactors.card - 1 : ℕ) : ℚ) = (N.primeFactors.card : ℚ) - 1 := by
    have hpos : 1 ≤ N.primeFactors.card := by
      have := Finset.card_pos.mpr ⟨r, hr⟩
      omega
    rw [Nat.cast_sub hpos]
    norm_num
  rw [hcastM, hcastN] at hProdLe
  simpa [mul_comm] using hProdLe