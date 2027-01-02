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

-- simp.AI include begin: cycle_235p_recip_sum_lt_30_31 sha256=851fcfe5ca9012f3e14417e5e6bbed0c901fc43625e4c2db811a7599c2b61905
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
-- simp.AI include end: cycle_235p_recip_sum_lt_30_31

theorem cycle_235p_amgm_power_lt (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    (31 / 30 : ℝ) ^ N.primeFactors.card * (N.primeFactors.card : ℝ) ^ N.primeFactors.card < (N : ℝ) := by
  set S := N.primeFactors with hS
  have hN2 : 2 ≤ N := by omega
  have hkpos : 0 < S.card := by
    by_contra hcon
    have hzero : S.card = 0 := by omega
    have hempty : S = ∅ := Finset.card_eq_zero.mp hzero
    have hprod := prod_primeFactors_squarefree N hsq
    rw [← hS, hempty] at hprod
    simp at hprod
    omega
  have hprodR : (∏ q ∈ S, (q : ℝ)) = (N : ℝ) := by
    have h := (prod_primeFactors_squarefree N hsq).symm
    rw [← hS] at h
    have h2 : ((∏ q ∈ S, q : ℕ) : ℝ) = ((N : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    exact h2
  have hz : ∀ q ∈ S, (0 : ℝ) ≤ ((q : ℝ))⁻¹ := by
    intro q hq
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors (hS ▸ hq)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP.pos
    positivity
  have hw : ∀ q ∈ S, (0 : ℝ) ≤ (1 : ℝ) := fun _ _ => zero_le_one
  have hsum1 : (∑ q ∈ S, (1 : ℝ)) = (S.card : ℝ) := by simp
  have hwsum : (0 : ℝ) < ∑ q ∈ S, (1 : ℝ) := by
    rw [hsum1]
    exact_mod_cast hkpos
  have hamgm := Real.geom_mean_le_arith_mean S (fun _ => (1 : ℝ)) (fun q => ((q : ℝ))⁻¹) hw hwsum hz
  have hprod1 : (∏ q ∈ S, ((q : ℝ))⁻¹ ^ (1 : ℝ)) = ((N : ℝ))⁻¹ := by
    have h1 : ∀ q ∈ S, ((q : ℝ))⁻¹ ^ (1 : ℝ) = ((q : ℝ))⁻¹ := fun q _ => Real.rpow_one _
    rw [Finset.prod_congr rfl h1, Finset.prod_inv_distrib, hprodR]
  have hnum : (∑ q ∈ S, (1 : ℝ) * ((q : ℝ))⁻¹) = ∑ q ∈ S, ((q : ℝ))⁻¹ := by
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hprod1, hsum1, hnum] at hamgm
  set sR := ∑ q ∈ S, ((q : ℝ))⁻¹ with hsR
  have hkne : S.card ≠ 0 := by omega
  have hpow : (((N : ℝ))⁻¹ ^ ((S.card : ℝ))⁻¹) ^ S.card
      ≤ ((∑ q ∈ S, ((q : ℝ))⁻¹) / (S.card : ℝ)) ^ S.card :=
    pow_le_pow_left₀ (by positivity) hamgm S.card
  have hLHS : (((N : ℝ))⁻¹ ^ ((S.card : ℝ))⁻¹) ^ S.card = ((N : ℝ))⁻¹ :=
    Real.rpow_inv_natCast_pow (by positivity) hkne
  rw [hLHS, div_pow, ← hsR] at hpow
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hppos : (0 : ℝ) < (S.card : ℝ) ^ S.card := pow_pos (by exact_mod_cast hkpos) _
  have hone : (1 : ℝ) ≤ (N : ℝ) * (sR ^ S.card / (S.card : ℝ) ^ S.card) := by
    have hm := mul_le_mul_of_nonneg_left hpow (le_of_lt hNpos)
    rwa [mul_inv_cancel₀ (ne_of_gt hNpos)] at hm
  have hmult : (S.card : ℝ) ^ S.card ≤ (N : ℝ) * sR ^ S.card := by
    have hm := mul_le_mul_of_nonneg_right hone (le_of_lt hppos)
    have h2 : (N : ℝ) * (sR ^ S.card / (S.card : ℝ) ^ S.card) * (S.card : ℝ) ^ S.card
        = (N : ℝ) * sR ^ S.card := by
      field_simp
    have h3 : (1 : ℝ) * (S.card : ℝ) ^ S.card
        ≤ (N : ℝ) * (sR ^ S.card / (S.card : ℝ) ^ S.card) * (S.card : ℝ) ^ S.card := hm
    rw [h2, one_mul] at h3
    exact h3
  have hsRlt : sR < (30 : ℝ) / 31 := by
    have h := cycle_235p_recip_sum_lt_30_31 p N hp hp7 hsq hN hderiv
    have hcast : ((∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ : ℚ) : ℝ) = sR := by
      rw [← hS]
      push_cast
      exact hsR.symm
    have h30R : (((30 : ℚ) / 31 : ℚ) : ℝ) = (30 : ℝ) / 31 := by push_cast; norm_num
    rw [← hcast, ← h30R]
    exact_mod_cast h
  have hsRnn : 0 ≤ sR := Finset.sum_nonneg (fun q hq => hz q hq)
  have hpowlt : sR ^ S.card < ((30 : ℝ) / 31) ^ S.card :=
    pow_lt_pow_left₀ hsRlt hsRnn hkne
  have hklt : (S.card : ℝ) ^ S.card < (N : ℝ) * ((30 : ℝ) / 31) ^ S.card := by
    have hm := mul_lt_mul_of_pos_left hpowlt hNpos
    linarith [hmult, hm]
  have hposb : (0 : ℝ) < ((31 : ℝ) / 30) ^ S.card := by positivity
  have hmul2 := mul_lt_mul_of_pos_left hklt hposb
  have hone2 : ((31 : ℝ) / 30) ^ S.card * ((30 : ℝ) / 31) ^ S.card = 1 := by
    rw [← mul_pow]
    norm_num
  have hfinal : ((31 : ℝ) / 30) ^ S.card * (S.card : ℝ) ^ S.card < (N : ℝ) := by
    calc ((31 : ℝ) / 30) ^ S.card * (S.card : ℝ) ^ S.card
        < ((31 : ℝ) / 30) ^ S.card * ((N : ℝ) * ((30 : ℝ) / 31) ^ S.card) := hmul2
      _ = (N : ℝ) * (((31 : ℝ) / 30) ^ S.card * ((30 : ℝ) / 31) ^ S.card) := by ring
      _ = (N : ℝ) := by rw [hone2, mul_one]
  exact hfinal
