import Mathlib

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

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

-- simp.AI include begin: least_prime_recip_lower_A sha256=224cd62a725e847ba364ff7fbd248df7fc573ebc1d969f987ab58b337c190717
theorem least_prime_recip_lower_A (N r : ℕ) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      ≤ (1 : ℚ) / (r : ℚ) + (N.primeFactors.card - 1) / (r + 1 : ℚ) := by
  have hsum : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = (r : ℚ)⁻¹ + ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹ := by
    rw [Finset.add_sum_erase (s := N.primeFactors) (f := fun q : ℕ => (q : ℚ)⁻¹) hr]
  rw [hsum]
  simp only [one_div]
  have hle : ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹
      ≤ ∑ q ∈ N.primeFactors.erase r, ((r + 1 : ℕ) : ℚ)⁻¹ := by
    refine Finset.sum_le_sum (fun q hq => ?_)
    have hqmem : q ∈ N.primeFactors := Finset.mem_of_mem_erase hq
    have hne : q ≠ r := Finset.ne_of_mem_erase hq
    have hge : r ≤ q := hrmin q hqmem
    have hge1 : r + 1 ≤ q := by omega
    have hcast : ((r + 1 : ℕ) : ℚ) ≤ (q : ℚ) := by exact_mod_cast hge1
    have hpos : (0 : ℚ) < ((r + 1 : ℕ) : ℚ) := by positivity
    exact inv_anti₀ hpos hcast
  have step : (r : ℚ)⁻¹ + ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹
      ≤ (r : ℚ)⁻¹ + ∑ q ∈ N.primeFactors.erase r, ((r + 1 : ℕ) : ℚ)⁻¹ :=
    add_le_add (le_refl _) hle
  refine le_trans step ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem hr, nsmul_eq_mul]
  have hcardpos : 1 ≤ N.primeFactors.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hcastsub : ((N.primeFactors.card - 1 : ℕ) : ℚ) = (N.primeFactors.card : ℚ) - 1 := by
    rw [Nat.cast_sub hcardpos]
    norm_num
  simp [div_eq_mul_inv, hcastsub]
-- simp.AI include end: least_prime_recip_lower_A

theorem cycle_excess_recip_lower (M N r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (1 : ℚ) / ((1 : ℚ) / (r : ℚ) + ((N.primeFactors.card : ℚ) - 1) / ((r : ℚ) + 1))
      ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  have h1 := inv_sum_eq_div M hM hsqM
  have h2 := inv_sum_eq_div N hN hsqN
  rw [hMN] at h1
  rw [hNM] at h2
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hNpos : (0 : ℚ) < (N : ℚ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hprod : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = 1 := by
    rw [h1, h2]
    field_simp
  have hSnonneg : 0 ≤ ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
    refine Finset.sum_nonneg (fun q _ => ?_)
    have : (0 : ℚ) ≤ (q : ℚ) := by positivity
    exact inv_nonneg.mpr this
  have hSne : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hprod
    exact zero_ne_one hprod
  have hSpos : (0 : ℚ) < ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ :=
    lt_of_le_of_ne hSnonneg (Ne.symm hSne)
  have hU := least_prime_recip_lower_A N r hN hsqN hr hrmin
  have hcardpos : 1 ≤ N.primeFactors.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hcastsub : ((N.primeFactors.card - 1 : ℕ) : ℚ) = (N.primeFactors.card : ℚ) - 1 := by
    rw [Nat.cast_sub hcardpos]
    norm_num
  have hle : (1 : ℚ) / ((1 : ℚ) / (r : ℚ) + ((N.primeFactors.card : ℚ) - 1) / ((r : ℚ) + 1))
      ≤ (1 : ℚ) / (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) :=
    one_div_le_one_div_of_le hSpos hU
  have hSM : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
      = (1 : ℚ) / (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) :=
    (eq_div_iff hSne).mpr hprod
  rw [hSM]
  exact hle
