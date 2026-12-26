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
