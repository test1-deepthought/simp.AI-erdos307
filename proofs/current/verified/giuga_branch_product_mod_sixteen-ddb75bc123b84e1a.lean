private lemma zmod16_prod_add_four (s : Finset ℕ) (a : ℕ → ZMod 16) :
    (∏ i ∈ s, (a i + 4)) =
      (∏ i ∈ s, a i) + 4 * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      rw [ih]
      rw [Finset.erase_insert hx]
      have hsum : ∑ i ∈ s, ∏ j ∈ (insert x s).erase i, a j
          = a x * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hxi : x ≠ i := by
          intro h
          exact hx (h ▸ hi)
        rw [Finset.erase_insert_of_ne hxi]
        rw [Finset.prod_insert (by simp [Finset.mem_erase, hx])]
      rw [hsum, Finset.prod_insert hx]
      have hexpand : (a x + 4) * (∏ i ∈ s, a i + 4 * ∑ i ∈ s, ∏ j ∈ s.erase i, a j)
          = a x * ∏ i ∈ s, a i
              + 4 * (∏ i ∈ s, a i + a x * ∑ i ∈ s, ∏ j ∈ s.erase i, a j)
              + 16 * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
        ring
      rw [hexpand]
      have h16s : (16 : ZMod 16) * (∑ i ∈ s, ∏ j ∈ s.erase i, a j) = 0 := by
        have h16 : (16 : ZMod 16) = 0 := by decide
        rw [h16]
        simp
      rw [h16s, add_zero]

-- simp.AI include begin: prod_cofactor_eq_pow sha256=e204763dd8f639f0f25bee8691efd0830a42dd8838959a4fc3a316896616b1b9
theorem prod_cofactor_eq_pow (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) :
    (∏ p ∈ M.primeFactors, M / p) = M ^ (M.primeFactors.card - 1) := by
  classical
  have hM0 : M ≠ 0 := by omega
  have hprod : (∏ p ∈ M.primeFactors, p) = M := by
    calc (∏ p ∈ M.primeFactors, p) = ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
          exact Finset.prod_congr rfl (fun p hp => by
            rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp), pow_one])
      _ = M := (Nat.prod_primeFactors_pow_factorization hM0).symm
  have hcast : ((∏ p ∈ M.primeFactors, M / p : ℕ) : ℚ) =
      ((M ^ (M.primeFactors.card - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    have hterm : ∀ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) = (M : ℚ) / (p : ℚ) := by
      intro p hp
      exact Nat.cast_div (Nat.dvd_of_mem_primeFactors hp) (by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity)
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    rw [Finset.prod_const, ← Nat.cast_prod, hprod, Nat.cast_pow]
    have hk : 1 ≤ M.primeFactors.card := by
      by_contra hcon
      push_neg at hcon
      have hzero : M.primeFactors.card = 0 := by omega
      have hempty : M.primeFactors = ∅ := Finset.card_eq_zero.mp hzero
      rw [hempty] at hprod
      simp at hprod
      omega
    have heqpow : (M : ℚ) ^ M.primeFactors.card =
        (M : ℚ) ^ (M.primeFactors.card - 1) * (M : ℚ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hne : (M : ℚ) ≠ 0 := by exact_mod_cast hM0
    rw [heqpow, mul_div_cancel_right₀ _ hne]
  exact_mod_cast hcast
-- simp.AI include end: prod_cofactor_eq_pow

private lemma zmod16_odd_sq_form (n : ℕ) (h : Odd n) :
    ∃ t : ZMod 16, (n : ZMod 16) ^ 2 = 1 + 8 * t := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
  have hj2 : k * (k + 1) = 2 * j := by omega
  refine ⟨(j : ZMod 16), ?_⟩
  have hsqnat : (2 * k + 1) ^ 2 = 1 + 8 * j := by
    calc (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      _ = 4 * (2 * j) + 1 := by rw [hj2]
      _ = 1 + 8 * j := by ring
  calc (((2 * k + 1 : ℕ) : ZMod 16)) ^ 2 = (((2 * k + 1) ^ 2 : ℕ) : ZMod 16) := by
        push_cast
        ring
    _ = ((1 + 8 * j : ℕ) : ZMod 16) := by rw [hsqnat]
    _ = 1 + 8 * (j : ZMod 16) := by push_cast; ring

private lemma zmod16_four_mul_one_add_eight_pow (t : ZMod 16) (n : ℕ) :
    (4 : ZMod 16) * (1 + 8 * t) ^ n = 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc (4 : ZMod 16) * (1 + 8 * t) ^ (n + 1)
          = ((4 : ZMod 16) * (1 + 8 * t) ^ n) * (1 + 8 * t) := by rw [pow_succ]; ring
        _ = (4 : ZMod 16) * (1 + 8 * t) := by rw [ih]
        _ = 4 := by
              calc (4 : ZMod 16) * (1 + 8 * t)
                  = 4 + (32 : ZMod 16) * t := by push_cast; ring
                _ = 4 := by
                      rw [show (32 : ZMod 16) = 0 from by decide]
                      ring

theorem giuga_branch_product_mod_sixteen (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hcard2 : 2 ≤ M.primeFactors.card) (hcardEven : Even M.primeFactors.card)
    (hsum8 : (∑ q ∈ M.primeFactors, q) % 8 = 6) :
    (∏ p ∈ M.primeFactors, (M / p + 4)) % 16 =
      (M ^ (M.primeFactors.card - 1) + 8) % 16 := by
  classical
  set S := M.primeFactors with hSdef
  set P := ∏ p ∈ S, (M / p + 4) with hPdef
  set σ := ∑ q ∈ S, q with hσdef
  have hcard2S : 2 ≤ S.card := by simpa [hSdef] using hcard2
  have hcardEvenS : Even S.card := by simpa [hSdef] using hcardEven
  have hprod : (∏ p ∈ S, M / p) = M ^ (S.card - 1) := by
    rw [hSdef]
    exact prod_cofactor_eq_pow M hsq hM
  have hprod_erase : ∀ p ∈ S, (∏ q ∈ S.erase p, M / q) = M ^ (S.card - 2) * p := by
    intro p hp
    have hp' : p ∈ M.primeFactors := by simpa [hSdef] using hp
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp'
    have hMpos : 0 < M := by omega
    have hpLe : p ≤ M := Nat.le_of_dvd hMpos hpdvd
    have hpPos : 0 < p := (Nat.prime_of_mem_primeFactors hp').pos
    have hdivPos : 0 < M / p := Nat.div_pos hpLe hpPos
    have hmul : (M / p) * (∏ q ∈ S.erase p, M / q) = M ^ (S.card - 1) := by
      have h := Finset.mul_prod_erase S (fun q => M / q) hp
      rw [hprod] at h
      simpa using h
    have hdivmul : (M / p) * p = M := by
      have h := Nat.mul_div_cancel' hpdvd
      rw [mul_comm] at h
      exact h
    have hmul2 : (M / p) * (M ^ (S.card - 2) * p) = M ^ (S.card - 1) := by
      have hexp : S.card - 2 + 1 = S.card - 1 := by omega
      calc (M / p) * (M ^ (S.card - 2) * p)
          = M ^ (S.card - 2) * ((M / p) * p) := by ring
        _ = M ^ (S.card - 2) * M := by rw [hdivmul]
        _ = M ^ (S.card - 2 + 1) := by rw [pow_succ]
        _ = M ^ (S.card - 1) := by rw [hexp]
    exact Nat.eq_of_mul_eq_mul_left hdivPos (hmul.trans hmul2.symm)
  have hT : (∑ p ∈ S, ∏ q ∈ S.erase p, ((M / q : ℕ) : ZMod 16))
      = (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) := by
    calc ∑ p ∈ S, ∏ q ∈ S.erase p, ((M / q : ℕ) : ZMod 16)
        = ∑ p ∈ S, ((∏ q ∈ S.erase p, M / q : ℕ) : ZMod 16) := by
            apply Finset.sum_congr rfl
            intro p hp
            exact (Nat.cast_prod (fun q => M / q) (S.erase p)).symm
      _ = ∑ p ∈ S, ((M ^ (S.card - 2) * p : ℕ) : ZMod 16) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [hprod_erase p hp]
      _ = (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) := by
            rw [hσdef]
            calc ∑ p ∈ S, ((M ^ (S.card - 2) * p : ℕ) : ZMod 16)
                = ∑ p ∈ S, ((M : ZMod 16) ^ (S.card - 2) * (p : ZMod 16)) := by
                    apply Finset.sum_congr rfl
                    intro p hp
                    push_cast
                    ring
              _ = (M : ZMod 16) ^ (S.card - 2) * (∑ p ∈ S, (p : ZMod 16)) := by
                    rw [Finset.mul_sum]
              _ = (M : ZMod 16) ^ (S.card - 2) * (↑(∑ p ∈ S, p) : ZMod 16) := by
                    congr 1
                    exact (Nat.cast_sum S (fun p => p)).symm
  have hPcast : (P : ZMod 16) =
      (M : ZMod 16) ^ (S.card - 1) + 4 * (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) := by
    have h1 : (P : ZMod 16) = ∏ p ∈ S, (((M / p : ℕ) : ZMod 16) + 4) := by
      rw [hPdef, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      push_cast
      ring
    calc (P : ZMod 16)
        = ∏ p ∈ S, (((M / p : ℕ) : ZMod 16) + 4) := h1
      _ = (∏ p ∈ S, ((M / p : ℕ) : ZMod 16)) +
            4 * ∑ p ∈ S, ∏ q ∈ S.erase p, ((M / q : ℕ) : ZMod 16) := by
            exact zmod16_prod_add_four S (fun p => ((M / p : ℕ) : ZMod 16))
      _ = ((∏ p ∈ S, M / p : ℕ) : ZMod 16) +
            4 * ((M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16)) := by
            rw [show (∏ p ∈ S, ((M / p : ℕ) : ZMod 16)) =
                ((∏ p ∈ S, M / p : ℕ) : ZMod 16) from
              (Nat.cast_prod (fun p => M / p) S).symm]
            rw [hT]
      _ = (M : ZMod 16) ^ (S.card - 1) +
            4 * (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) := by
            rw [show ((∏ p ∈ S, M / p : ℕ) : ZMod 16) =
                ((M ^ (S.card - 1) : ℕ) : ZMod 16) from by rw [hprod]]
            rw [Nat.cast_pow]
            ring
  obtain ⟨t, ht⟩ := zmod16_odd_sq_form M hodd
  obtain ⟨r, hr⟩ := hcardEvenS
  have hpow : (M : ZMod 16) ^ (S.card - 2) = ((M : ZMod 16) ^ 2) ^ (r - 1) := by
    rw [← pow_mul]
    congr 1
    omega
  have hMpow4 : (4 : ZMod 16) * (M : ZMod 16) ^ (S.card - 2) = 4 := by
    rw [hpow, ht]
    exact zmod16_four_mul_one_add_eight_pow t (r - 1)
  have hsumS : σ % 8 = 6 := by
    rw [hσdef, hSdef]
    exact hsum8
  have hσeq : σ = 8 * (σ / 8) + 6 := by
    have hdm := Nat.div_add_mod σ 8
    rw [hsumS] at hdm
    exact hdm.symm
  have hσ4 : (4 : ZMod 16) * (σ : ZMod 16) = 8 := by
    have hσeqZ : (σ : ZMod 16) =
        (8 : ZMod 16) * ((σ / 8 : ℕ) : ZMod 16) + 6 := by
      have h1 : (σ : ZMod 16) = ((8 * (σ / 8) + 6 : ℕ) : ZMod 16) :=
        congrArg (fun x : ℕ => (x : ZMod 16)) hσeq
      refine h1.trans ?_
      push_cast
      ring
    calc (4 : ZMod 16) * (σ : ZMod 16)
        = (4 : ZMod 16) * ((8 : ZMod 16) * ((σ / 8 : ℕ) : ZMod 16) + 6) := by
            rw [hσeqZ]
      _ = (32 : ZMod 16) * ((σ / 8 : ℕ) : ZMod 16) + 24 := by ring
      _ = 0 * ((σ / 8 : ℕ) : ZMod 16) + 8 := by
            rw [show (32 : ZMod 16) = 0 from by decide,
                show (24 : ZMod 16) = 8 from by decide]
      _ = 8 := by ring
  have hterm : (4 : ZMod 16) * (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16) = 8 := by
    calc (4 : ZMod 16) * (M : ZMod 16) ^ (S.card - 2) * (σ : ZMod 16)
        = ((4 : ZMod 16) * (M : ZMod 16) ^ (S.card - 2)) * (σ : ZMod 16) := by ring
      _ = (4 : ZMod 16) * (σ : ZMod 16) := by rw [hMpow4]
      _ = 8 := hσ4
  have hPcast2 : (P : ZMod 16) =
      ((M ^ (M.primeFactors.card - 1) + 8 : ℕ) : ZMod 16) := by
    have hMexp : (M : ZMod 16) ^ (S.card - 1) =
        ((M ^ (M.primeFactors.card - 1) : ℕ) : ZMod 16) := by
      rw [Nat.cast_pow]
    calc (P : ZMod 16)
        = (M : ZMod 16) ^ (S.card - 1) + 8 := by rw [hPcast, hterm]
      _ = ((M ^ (M.primeFactors.card - 1) : ℕ) : ZMod 16) + 8 := by rw [hMexp]
      _ = ((M ^ (M.primeFactors.card - 1) + 8 : ℕ) : ZMod 16) := by
            simpa using (Nat.cast_add (M ^ (M.primeFactors.card - 1)) 8).symm
  have hPmod : P % 16 = (M ^ (M.primeFactors.card - 1) + 8) % 16 := by
    have h := (ZMod.natCast_eq_natCast_iff' P
      (M ^ (M.primeFactors.card - 1) + 8) 16).mp hPcast2
    simpa using h
  simpa [hPdef, hSdef] using hPmod
