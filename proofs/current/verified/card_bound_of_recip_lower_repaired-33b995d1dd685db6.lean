-- target source

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree

-- simp.AI include begin: recip_sum_pow_ge sha256=82be7e495932d198000390ceef5de456f91c020c3ae32271964737a3971384c6
theorem recip_sum_pow_ge (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty) :
    (P.card : ℚ) ^ P.card ≤ (∑ p ∈ P, (p : ℚ)⁻¹) ^ P.card * ∏ p ∈ P, (p : ℚ) := by
  have hkpos : 0 < P.card := Finset.card_pos.mpr hne
  have hk : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hkpos
  have hz : ∀ p ∈ P, (0 : ℝ) ≤ ((p : ℝ))⁻¹ := fun p hp => by
    have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP p hp).pos
    positivity
  have hw : ∑ i ∈ P, ((P.card : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hk)
  have h := Real.geom_mean_le_arith_mean_weighted P (fun _ : ℕ => ((P.card : ℝ))⁻¹)
      (fun p : ℕ => ((p : ℝ))⁻¹) (fun i _ => by positivity) hw hz
  have hrhs : ∑ i ∈ P, ((P.card : ℝ))⁻¹ * ((i : ℝ))⁻¹
      = (∑ i ∈ P, ((i : ℝ))⁻¹) / (P.card : ℝ) := by
    rw [div_eq_inv_mul, Finset.mul_sum]
  rw [hrhs] at h
  set S : ℝ := ∑ i ∈ P, ((i : ℝ))⁻¹ with hSdef
  have hstep : (∏ i ∈ P, ((i : ℝ))⁻¹ ^ ((P.card : ℝ))⁻¹) ^ P.card
      ≤ (S / (P.card : ℝ)) ^ P.card :=
    pow_le_pow_left₀ (Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hz i hi) _) h P.card
  have hbase : (∏ i ∈ P, ((i : ℝ))⁻¹ ^ ((P.card : ℝ))⁻¹) ^ P.card
      = ∏ i ∈ P, ((i : ℝ))⁻¹ := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hp0 : (0 : ℝ) ≤ ((p : ℝ))⁻¹ := hz p hp
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
    have hmul : ((P.card : ℝ))⁻¹ * (P.card : ℝ) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  rw [hbase] at hstep
  have hPk : (0 : ℝ) < (P.card : ℝ) ^ P.card := pow_pos hk _
  have hsq : (P.card : ℝ) ^ P.card * (S / (P.card : ℝ)) ^ P.card = S ^ P.card := by
    rw [div_pow, ← mul_div_assoc]
    exact mul_div_cancel_left₀ _ (ne_of_gt hPk)
  have h1 : (P.card : ℝ) ^ P.card * ∏ i ∈ P, ((i : ℝ))⁻¹ ≤ S ^ P.card := by
    have h2 := mul_le_mul_of_nonneg_left hstep (le_of_lt hPk)
    rw [hsq] at h2
    exact h2
  have hpr : (0 : ℝ) < ∏ i ∈ P, (i : ℝ) := by
    apply Finset.prod_pos
    intro i hi
    exact_mod_cast (hP i hi).pos
  have hone : (∏ i ∈ P, ((i : ℝ))⁻¹) * (∏ i ∈ P, (i : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i hi
    have hi0 : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (hP i hi).pos
    exact inv_mul_cancel₀ (ne_of_gt hi0)
  have h3 : (P.card : ℝ) ^ P.card * (∏ i ∈ P, ((i : ℝ))⁻¹) * (∏ i ∈ P, (i : ℝ))
      = (P.card : ℝ) ^ P.card := by
    rw [mul_assoc, hone, mul_one]
  have h4 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpr)
  rw [h3] at h4
  have hlc : (((P.card : ℚ)) ^ P.card : ℝ) = (P.card : ℝ) ^ P.card := by
    push_cast
    ring
  have hrc : (((∑ p ∈ P, (p : ℚ)⁻¹) ^ P.card * ∏ p ∈ P, (p : ℚ) : ℚ) : ℝ)
      = S ^ P.card * ∏ i ∈ P, (i : ℝ) := by
    push_cast
    rw [hSdef]
  have hQ : (((P.card : ℚ)) ^ P.card : ℝ)
      ≤ (((∑ p ∈ P, (p : ℚ)⁻¹) ^ P.card * ∏ p ∈ P, (p : ℚ) : ℚ) : ℝ) := by
    rw [hlc, hrc]
    exact h4
  exact_mod_cast hQ
-- simp.AI include end: recip_sum_pow_ge
theorem card_bound_of_recip_lower_repaired (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hcard : 8 ≤ M.primeFactors.card) :
    (M.primeFactors.card : ℚ) ^ M.primeFactors.card ≤ (M : ℚ) * (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) ^ M.primeFactors.card := by
  have hne : M.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  have hprime : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have h := recip_sum_pow_ge M.primeFactors hprime hne
  have hprodNat : M = ∏ p ∈ M.primeFactors, p := prod_primeFactors_squarefree M hsq
  have hcast : (∏ p ∈ M.primeFactors, (p : ℚ)) = ((∏ p ∈ M.primeFactors, p : ℕ) : ℚ) := by
    push_cast
    rfl
  have hprodQ2 : (∏ p ∈ M.primeFactors, (p : ℚ)) = (M : ℚ) := by
    rw [hcast, ← hprodNat]
  rw [hprodQ2] at h
  rw [mul_comm]
  exact h
