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

theorem cycle_gm_two_sided_bracket (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M.primeFactors.card ^ M.primeFactors.card * M ^ (M.primeFactors.card - 1) ≤ N ^ M.primeFactors.card ∧ N.primeFactors.card ^ N.primeFactors.card * N ^ (N.primeFactors.card - 1) ≤ M ^ N.primeFactors.card := by
  have hside : ∀ A B : ℕ, 2 ≤ A → Squarefree A → (∑ p ∈ A.primeFactors, A / p) = B →
      A.primeFactors.card ^ A.primeFactors.card * A ^ (A.primeFactors.card - 1) ≤ B ^ A.primeFactors.card := by
    intro A B hA hsq hAB
    have hA0 : A ≠ 0 := by omega
    have hne : A.primeFactors.Nonempty := by
      obtain ⟨p, hpP, hpdvd⟩ := Nat.exists_prime_and_dvd (show A ≠ 1 by omega)
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hpP, hpdvd, hA0⟩⟩
    have hcard : 1 ≤ A.primeFactors.card := Finset.Nonempty.card_pos hne
    have hP : ∀ p ∈ A.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hsum : ∑ p ∈ A.primeFactors, (p : ℚ)⁻¹ = (B : ℚ) / A := by
      have h := inv_sum_eq_div A hA hsq
      rw [hAB] at h
      exact h
    have hprod : ∏ p ∈ A.primeFactors, (p : ℚ) = (A : ℚ) := by
      have h3 := prod_primeFactors_squarefree A hsq
      have h4 : ((∏ p ∈ A.primeFactors, p : ℕ) : ℚ) = (A : ℚ) := by
        exact_mod_cast h3.symm
      rw [Nat.cast_prod] at h4
      simpa using h4
    have h1 := recip_sum_pow_ge A.primeFactors hP hne
    rw [hsum, hprod] at h1
    have hAq : (0 : ℚ) < (A : ℚ) := by exact_mod_cast (show 0 < A by omega)
    have hmul := mul_le_mul_of_nonneg_right h1
      (le_of_lt (pow_pos hAq (A.primeFactors.card - 1)))
    have hAk : (A : ℚ) ^ A.primeFactors.card = (A : ℚ) ^ (A.primeFactors.card - 1) * (A : ℚ) := by
      calc (A : ℚ) ^ A.primeFactors.card = (A : ℚ) ^ (A.primeFactors.card - 1 + 1) := by
            rw [Nat.sub_add_cancel hcard]
        _ = (A : ℚ) ^ (A.primeFactors.card - 1) * (A : ℚ) := by rw [pow_succ]
    have hAcomm : (A : ℚ) * (A : ℚ) ^ (A.primeFactors.card - 1) = (A : ℚ) ^ A.primeFactors.card := by
      rw [mul_comm, ← hAk]
    have hrhs : ((B : ℚ) / A) ^ A.primeFactors.card * (A : ℚ) * (A : ℚ) ^ (A.primeFactors.card - 1)
        = (B : ℚ) ^ A.primeFactors.card := by
      rw [mul_assoc, hAcomm, ← mul_pow]
      congr 1
      exact div_mul_cancel₀ (B : ℚ) (ne_of_gt hAq)
    have hfin : (A.primeFactors.card : ℚ) ^ A.primeFactors.card * (A : ℚ) ^ (A.primeFactors.card - 1)
        ≤ (B : ℚ) ^ A.primeFactors.card := by
      calc (A.primeFactors.card : ℚ) ^ A.primeFactors.card * (A : ℚ) ^ (A.primeFactors.card - 1)
          ≤ ((B : ℚ) / A) ^ A.primeFactors.card * (A : ℚ) * (A : ℚ) ^ (A.primeFactors.card - 1) := hmul
        _ = (B : ℚ) ^ A.primeFactors.card := hrhs
    have hcast : ((A.primeFactors.card ^ A.primeFactors.card * A ^ (A.primeFactors.card - 1) : ℕ) : ℚ)
        ≤ ((B ^ A.primeFactors.card : ℕ) : ℚ) := by
      push_cast
      exact hfin
    exact_mod_cast hcast
  exact ⟨hside M N hM hsqM hMN, hside N M hN hsqN hNM⟩
