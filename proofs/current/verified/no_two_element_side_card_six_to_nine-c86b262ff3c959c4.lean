import Mathlib

-- simp.AI include begin: no_two_element_side_card_five sha256=3aca60f6563d903ae460287ea0c1f3e8a8e5100e11ef47e80faf4acbf1424d24
-- simp.AI include begin: no_two_element_side_card_four sha256=956abe9159370b67583bd4a5c1f838bde29c128045c228c8b028488fddb94e4f
-- simp.AI include begin: no_two_element_side_card_three sha256=1eadcbfffa55cae1dd5931399cd0bee39ef674c2d7cd982ebc128c2c232373d5
-- three-prime stratum of the two-element side

-- simp.AI include begin: two_element_side_recip_gt_one sha256=521052faff8e6870c4c60a5877811ee932d389dd431bca04a3ab2cc45f1a73f9
-- two-element side forces reciprocal excess on the other side

-- simp.AI include begin: cycle_two_element_side sha256=7c0a98c8ffb99429584658551ba628bca2ad37100946f224981b8e60348f926f
theorem cycle_two_element_side (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hcard : N.primeFactors.card = 2) :
    ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 ≠ q2 ∧ N = q1 * q2 ∧ M = q1 + q2 := by
  obtain ⟨q1, q2, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hq1mem : q1 ∈ N.primeFactors := by rw [hset]; simp
  have hq2mem : q2 ∈ N.primeFactors := by rw [hset]; simp
  have hq1 : Nat.Prime q1 := Nat.prime_of_mem_primeFactors hq1mem
  have hq2 : Nat.Prime q2 := Nat.prime_of_mem_primeFactors hq2mem
  have hprod : N = q1 * q2 := by
    have h := Nat.prod_primeFactors_of_squarefree hsq
    rw [hset, Finset.prod_pair hne] at h
    simpa using h.symm
  have hdiv1 : N / q1 = q2 := by
    rw [hprod, Nat.mul_div_cancel_left q2 hq1.pos]
  have hdiv2 : N / q2 = q1 := by
    rw [hprod, mul_comm, Nat.mul_div_cancel_left q1 hq2.pos]
  have hsum : (∑ r ∈ N.primeFactors, N / r) = q1 + q2 := by
    rw [hset, Finset.sum_pair hne, hdiv1, hdiv2, add_comm]
  exact ⟨q1, q2, hq1, hq2, hne, hprod, by rw [← hsum]; exact hNM.symm⟩
-- simp.AI include end: cycle_two_element_side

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

theorem two_element_side_recip_gt_one (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M)
    (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2) :
    (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  obtain ⟨q1, q2, hq1, hq2, hne, hNq, hMq⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcardN
  have hprod : q1 + q2 < q1 * q2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · calc q1 + q2 < q2 + q2 := by omega
        _ = 2 * q2 := by ring
        _ ≤ q1 * q2 := Nat.mul_le_mul_right q2 hq1.two_le
    · calc q1 + q2 < q1 + q1 := by omega
        _ = 2 * q1 := by ring
        _ ≤ q2 * q1 := Nat.mul_le_mul_right q1 hq2.two_le
        _ = q1 * q2 := by ring
  have hrec := (recip_sum_eq_div_of_cycle M N hM hN hsqM hsqN hMN hNM).1
  have hMNlt : M < N := by
    rw [hMq, hNq]
    exact hprod
  have hpos : (0 : ℚ) < (M : ℚ) := by
    have h0 : 0 < M := by omega
    exact_mod_cast h0
  rw [hrec, one_lt_div hpos]
  have hlt : (M : ℚ) < (N : ℚ) := by exact_mod_cast hMNlt
  simpa using hlt
-- simp.AI include end: two_element_side_recip_gt_one

-- simp.AI include begin: three_prime_recip_gt_one sha256=8ad99e5bf8b1648c759975ba8a89bb97c456958d40594cc62f97abdc9f892a29
theorem card_two_recip_le (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    (p : ℚ)⁻¹ + (q : ℚ)⁻¹ ≤ 5 / 6 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hq3 : 3 ≤ q := by omega
    have h1 : ((p : ℚ))⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
    have h2 : ((q : ℚ))⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq3)
    linarith
  · have hp3 : 3 ≤ p := by omega
    have h1 : ((q : ℚ))⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq2)
    have h2 : ((p : ℚ))⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp3)
    linarith

theorem three_prime_recip_gt_one (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card = 3) (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) : P = {2, 3, 5} := by
  have hmem : ∀ p ∈ P, p = 2 ∨ p = 3 ∨ p = 5 := by
    intro p hp
    have hpprime : Nat.Prime p := hP p hp
    have hcard_erase : (P.erase p).card = 2 := by
      rw [Finset.card_erase_of_mem hp, hcard]
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard_erase
    have haP : a ∈ P := by
      have : a ∈ P.erase p := by rw [hset]; simp
      exact Finset.mem_of_mem_erase this
    have hbP : b ∈ P := by
      have : b ∈ P.erase p := by rw [hset]; simp
      exact Finset.mem_of_mem_erase this
    have hsum_erase : ∑ x ∈ P.erase p, (x : ℚ)⁻¹ = (a : ℚ)⁻¹ + (b : ℚ)⁻¹ := by
      rw [hset, Finset.sum_pair hab]
    have hsplit : (p : ℚ)⁻¹ + ∑ x ∈ P.erase p, (x : ℚ)⁻¹ = ∑ x ∈ P, (x : ℚ)⁻¹ :=
      Finset.add_sum_erase P (fun x : ℕ => (x : ℚ)⁻¹) hp
    have hle : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ ≤ 5 / 6 :=
      card_two_recip_le a b (hP a haP) (hP b hbP) hab
    have hinv : (1 : ℚ) / 6 < (p : ℚ)⁻¹ := by linarith
    have hp6 : (p : ℚ) < 6 := by
      by_contra hcon
      have hcon' : (6 : ℚ) ≤ (p : ℚ) := by
        have hlt : ¬ ((p : ℚ) < 6) := hcon
        linarith
      have hle6 : (p : ℚ)⁻¹ ≤ ((6 : ℚ))⁻¹ := inv_anti₀ (by norm_num) hcon'
      norm_num at hle6
      linarith
    have hp6n : p < 6 := by exact_mod_cast hp6
    have hp2 : 2 ≤ p := hpprime.two_le
    interval_cases p <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact absurd hpprime (by decide)
  have hsub : P ⊆ {2, 3, 5} := by
    intro p hp
    rcases hmem p hp with rfl | rfl | rfl <;> simp
  have hcard' : ({2, 3, 5} : Finset ℕ).card ≤ P.card := by
    rw [hcard]; decide
  exact Finset.eq_of_subset_of_card_le hsub hcard'
-- simp.AI include end: three_prime_recip_gt_one

theorem no_two_element_side_card_three (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) (hcardM : M.primeFactors.card = 3) : False := by
  have hgt : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ :=
    two_element_side_recip_gt_one M N hM hN hsqM hsqN hMN hNM hcardN
  have hP : ∀ p ∈ M.primeFactors, Nat.Prime p := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  have hset : M.primeFactors = {2, 3, 5} :=
    three_prime_recip_gt_one M.primeFactors hP hcardM hgt
  have hM30 : M = 30 := by
    have hprod := Nat.prod_primeFactors_of_squarefree hsqM
    rw [hset] at hprod
    norm_num at hprod
    omega
  have hN31 : N = 31 := by
    have hD30 : (∑ p ∈ M.primeFactors, M / p) = 31 := by
      rw [hset, hM30]
      norm_num
    rw [← hMN]
    exact hD30
  rw [hN31] at hcardN
  have hpr : Nat.Prime 31 := by norm_num
  rw [hpr.primeFactors] at hcardN
  simp at hcardN
-- simp.AI include end: no_two_element_side_card_three

-- ===== four-prime stratum of the two-element side =====

theorem sum_inv_odd_primes_le (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) (h2 : ∀ p ∈ T, p ≠ 2)
    (hpos : 1 ≤ T.card) :
    ∑ p ∈ T, (p : ℚ)⁻¹ ≤ 1 / 3 + ((T.card : ℚ) - 1) / 5 := by
  classical
  set T3 : Finset ℕ := T.filter (fun p => p = 3) with hT3d
  set Tr : Finset ℕ := T.filter (fun p => ¬ p = 3) with hTrd
  have hsum : (∑ p ∈ T3, (p : ℚ)⁻¹) + (∑ p ∈ Tr, (p : ℚ)⁻¹) = ∑ p ∈ T, (p : ℚ)⁻¹ := by
    rw [hT3d, hTrd]
    exact Finset.sum_filter_add_sum_filter_not T (fun p => p = 3) (fun p : ℕ => (p : ℚ)⁻¹)
  have hcard : T3.card + Tr.card = T.card := by
    have h := Finset.sum_filter_add_sum_filter_not (s := T) (p := fun p => p = 3)
      (f := fun _ : ℕ => (1 : ℕ))
    simpa [hT3d, hTrd, Finset.sum_const, nsmul_eq_mul] using h
  have hT3le : T3.card ≤ 1 := by
    have hsub : T3 ⊆ {3} := by
      intro x hx
      rw [hT3d] at hx
      simp only [Finset.mem_filter] at hx
      simp [hx.2]
    have hle := Finset.card_le_card hsub
    simpa using hle
  have hb3 : ∑ p ∈ T3, (p : ℚ)⁻¹ = (T3.card : ℚ) * (1 / 3) := by
    have hc : ∀ p ∈ T3, (p : ℚ)⁻¹ = (1 : ℚ) / 3 := by
      intro p hp
      rw [hT3d] at hp
      simp only [Finset.mem_filter] at hp
      rw [hp.2]
      norm_num
    rw [Finset.sum_congr rfl hc]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hbr : ∑ p ∈ Tr, (p : ℚ)⁻¹ ≤ (Tr.card : ℚ) * (1 / 5) := by
    have hle : ∀ p ∈ Tr, (p : ℚ)⁻¹ ≤ (1 : ℚ) / 5 := by
      intro p hp
      rw [hTrd] at hp
      simp only [Finset.mem_filter] at hp
      have hpp : Nat.Prime p := hT p hp.1
      have hpne2 : p ≠ 2 := h2 p hp.1
      have hpne3 : p ≠ 3 := hp.2
      have hp5 : 5 ≤ p := by
        have h2le : 2 ≤ p := hpp.two_le
        rcases lt_or_ge p 5 with hlt | hge
        · interval_cases p
          · exact absurd rfl hpne2
          · exact absurd rfl hpne3
          · exfalso
            have := hpp
            norm_num at this
        · exact hge
      have hq : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
      calc (p : ℚ)⁻¹ ≤ ((5 : ℚ))⁻¹ := inv_anti₀ (by norm_num) hq
        _ = (1 : ℚ) / 5 := by norm_num
    calc ∑ p ∈ Tr, (p : ℚ)⁻¹ ≤ ∑ p ∈ Tr, ((1 : ℚ) / 5) := Finset.sum_le_sum hle
      _ = (Tr.card : ℚ) * (1 / 5) := by simp [Finset.sum_const, nsmul_eq_mul]
  rcases Nat.lt_or_ge T3.card 1 with h0 | h1
  · have h0' : T3.card = 0 := by omega
    have hTrc : Tr.card = T.card := by omega
    have hT1 : (1 : ℚ) ≤ (T.card : ℚ) := by exact_mod_cast hpos
    calc ∑ p ∈ T, (p : ℚ)⁻¹ = (∑ p ∈ T3, (p : ℚ)⁻¹) + (∑ p ∈ Tr, (p : ℚ)⁻¹) := hsum.symm
      _ ≤ (T3.card : ℚ) * (1 / 3) + (Tr.card : ℚ) * (1 / 5) := by
          rw [hb3]; linarith
      _ = (Tr.card : ℚ) * (1 / 5) := by rw [h0']; push_cast; ring
      _ = (T.card : ℚ) * (1 / 5) := by rw [hTrc]
      _ ≤ 1 / 3 + ((T.card : ℚ) - 1) / 5 := by linarith
  · have h1' : T3.card = 1 := by omega
    have hTrc : Tr.card = T.card - 1 := by omega
    have hTsub : ((T.card - 1 : ℕ) : ℚ) = (T.card : ℚ) - 1 := by
      rw [Nat.cast_sub hpos]
      norm_num
    calc ∑ p ∈ T, (p : ℚ)⁻¹ = (∑ p ∈ T3, (p : ℚ)⁻¹) + (∑ p ∈ Tr, (p : ℚ)⁻¹) := hsum.symm
      _ ≤ (T3.card : ℚ) * (1 / 3) + (Tr.card : ℚ) * (1 / 5) := by
          rw [hb3]; linarith
      _ = 1 / 3 + ((T.card : ℚ) - 1) / 5 := by
          rw [h1', hTrc, hTsub]; norm_num; ring

theorem sum_inv_four_primes_le (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) (hcard : T.card = 4) :
    ∑ p ∈ T, (p : ℚ)⁻¹ ≤ 37 / 30 := by
  classical
  by_cases h2 : (2 : ℕ) ∈ T
  · have hins : insert 2 (T.erase 2) = T := Finset.insert_erase h2
    have hnot : (2 : ℕ) ∉ T.erase 2 := by simp
    have hcard' : (T.erase 2).card = 3 := by
      rw [Finset.card_erase_of_mem h2, hcard]
    have hT' : ∀ p ∈ T.erase 2, Nat.Prime p := fun p hp => hT p (Finset.mem_of_mem_erase hp)
    have h2' : ∀ p ∈ T.erase 2, p ≠ 2 := fun p hp => Finset.ne_of_mem_erase hp
    have hsum : ∑ p ∈ T, (p : ℚ)⁻¹ = 1 / 2 + ∑ p ∈ T.erase 2, (p : ℚ)⁻¹ := by
      conv_lhs => rw [← hins]
      rw [Finset.sum_insert hnot]
      norm_num
    have hb := sum_inv_odd_primes_le (T.erase 2) hT' h2' (by omega)
    rw [hcard'] at hb
    rw [hsum]
    norm_num at hb ⊢
    linarith
  · have h2' : ∀ p ∈ T, p ≠ 2 := by
      intro p hp hp2
      exact h2 (hp2 ▸ hp)
    have hb := sum_inv_odd_primes_le T hT h2' (by omega)
    rw [hcard] at hb
    norm_num at hb ⊢
    linarith

theorem small_prime_factor_bound (M N r s : ℕ) (hr : 0 < r) (hrs : r < s) (hMsum : M = r + s)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNprod : N = r * s)
    (hM2 : 2 ≤ M) (hsqM : Squarefree M) :
    (r : ℚ) < 2 * ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  have hlt : r * M < 2 * N := by
    rw [hMsum, hNprod]
    nlinarith
  have hS := inv_sum_eq_div M hM2 hsqM
  rw [hS, hMN, hNprod]
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have : (0 : ℕ) < M := by omega
    exact_mod_cast this
  rw [← mul_div_assoc, lt_div_iff₀ hMpos, hMsum]
  have hq : ((r * (r + s) : ℕ) : ℚ) < ((2 * (r * s) : ℕ) : ℚ) := by
    have h' : r * (r + s) < 2 * (r * s) := by
      rw [← hMsum, ← hNprod]
      exact hlt
    exact_mod_cast h'
  push_cast at hq ⊢
  linarith

theorem no_two_element_side_card_four (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) (hcardM : M.primeFactors.card = 4) : False := by
  obtain ⟨q1, q2, hq1p, hq2p, hne, hNprod, hMsum⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcardN
  have hex : ∃ r s : ℕ, Nat.Prime r ∧ 0 < r ∧ r < s ∧ M = r + s ∧ N = r * s := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨q1, q2, hq1p, hq1p.pos, h, hMsum, hNprod⟩
    · exact ⟨q2, q1, hq2p, hq2p.pos, h, by omega, by rw [hNprod, mul_comm]⟩
  obtain ⟨r, s, hrp, hr0, hrs, hMs, hNs⟩ := hex
  have hbound : (r : ℚ) < 2 * ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ :=
    small_prime_factor_bound M N r s hr0 hrs hMs hMN hNs hM hsqM
  have hT : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hS4 := sum_inv_four_primes_le M.primeFactors hT hcardM
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · have hrval : r = 2 := by
      have := hrp.two_le
      omega
    have h2dvdN : 2 ∣ N := by
      rw [hNs, hrval]
      exact dvd_mul_right 2 s
    have hcopM2 : Nat.Coprime M 2 := hcop.coprime_dvd_right h2dvdN
    have hnotdvd : ¬ (2 ∣ M) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcopM2.symm
    have h2not : (2 : ℕ) ∉ M.primeFactors := by
      intro hmem
      exact hnotdvd (Nat.mem_primeFactors.mp hmem).2.1
    have h2' : ∀ p ∈ M.primeFactors, p ≠ 2 := by
      intro p hp hp2
      exact h2not (hp2 ▸ hp)
    have hb := sum_inv_odd_primes_le M.primeFactors hT h2' (by omega)
    rw [hcardM] at hb
    norm_num at hb
    have hrq : (r : ℚ) = 2 := by exact_mod_cast hrval
    rw [hrq] at hbound
    linarith
  · have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr3
    linarith
-- simp.AI include end: no_two_element_side_card_four

theorem no_two_element_side_card_five (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) (hcardM : M.primeFactors.card = 5) : False := by
  obtain ⟨q1, q2, hq1p, hq2p, hne, hNprod, hMsum⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcardN
  have hex : ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ 0 < r ∧ r < s ∧ M = r + s ∧ N = r * s := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨q1, q2, hq1p, hq2p, hq1p.pos, h, hMsum, hNprod⟩
    · exact ⟨q2, q1, hq2p, hq1p, hq2p.pos, h, by omega, by rw [hNprod, mul_comm]⟩
  obtain ⟨r, s, hrp, hsp, hr0, hrs, hMs, hNs⟩ := hex
  have hbound : (r : ℚ) < 2 * ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ :=
    small_prime_factor_bound M N r s hr0 hrs hMs hMN hNs hM hsqM
  have hT : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hSeq : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = (N : ℚ) / (M : ℚ) := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have : (0 : ℕ) < M := by omega
    exact_mod_cast this
  by_cases h2M : (2 : ℕ) ∈ M.primeFactors
  · -- 2 divides M: the reciprocal sum is at most 43/30
    have hins : insert 2 (M.primeFactors.erase 2) = M.primeFactors := Finset.insert_erase h2M
    have hnot : (2 : ℕ) ∉ M.primeFactors.erase 2 := by simp
    have hcard' : (M.primeFactors.erase 2).card = 4 := by
      rw [Finset.card_erase_of_mem h2M, hcardM]
    have hT' : ∀ p ∈ M.primeFactors.erase 2, Nat.Prime p :=
      fun p hp => hT p (Finset.mem_of_mem_erase hp)
    have h2' : ∀ p ∈ M.primeFactors.erase 2, p ≠ 2 := fun p hp => Finset.ne_of_mem_erase hp
    have hsum : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
        = 1 / 2 + ∑ p ∈ M.primeFactors.erase 2, (p : ℚ)⁻¹ := by
      conv_lhs => rw [← hins]
      rw [Finset.sum_insert hnot]
      norm_num
    have hb := sum_inv_odd_primes_le (M.primeFactors.erase 2) hT' h2' (by omega)
    rw [hcard'] at hb
    norm_num at hb
    have hS : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ ≤ 43 / 30 := by
      rw [hsum]
      linarith
    have h2dvdM : 2 ∣ M := (Nat.mem_primeFactors.mp h2M).2.1
    have hcop2N : Nat.Coprime 2 N := by
      have h1 : Nat.Coprime N 2 := hcop.symm.coprime_dvd_right h2dvdM
      exact h1.symm
    have hnot2N : ¬ (2 ∣ N) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2N
    have hr3 : 3 ≤ r := by
      rcases lt_or_ge r 3 with hlt | hge
      · have hrval : r = 2 := by
          have := hrp.two_le
          omega
        exact absurd (by rw [hNs, hrval]; exact dvd_mul_right 2 s) hnot2N
      · exact hge
    have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr3
    linarith
  · -- 2 does not divide M: the reciprocal sum is at most 17/15
    have h2' : ∀ p ∈ M.primeFactors, p ≠ 2 := by
      intro p hp hp2
      exact h2M (hp2 ▸ hp)
    have hb := sum_inv_odd_primes_le M.primeFactors hT h2' (by omega)
    rw [hcardM] at hb
    norm_num at hb
    rcases lt_or_ge r 3 with hr3 | hr3
    · have hrval : r = 2 := by
        have := hrp.two_le
        omega
      have hs3 : 3 ≤ s := by omega
      have hge : (6 / 5 : ℚ) ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
        rw [hSeq, hNs, hMs, hrval]
        have hs3q : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
        have hden : (0 : ℚ) < 2 + (s : ℚ) := by linarith
        push_cast
        rw [le_div_iff₀ hden]
        nlinarith
      linarith
    · have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr3
      linarith
-- simp.AI include end: no_two_element_side_card_five

-- simp.AI include begin: sum_inv_prime_card_le_nine sha256=85f2cfd04754ecc73ae58a03e81dbece8f2d62c1d0ce23942ad3a126474553c8
-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
theorem sum_inv_le_nth (r : ℕ → Prop) [DecidablePred r] (hinf : (Set.ofPred r).Infinite)
    (hpos : ∀ x, r x → 0 < x) :
    ∀ (n : ℕ) (T : Finset ℕ), T.card = n → (∀ p ∈ T, r p) →
      ∑ p ∈ T, (p : ℚ)⁻¹ ≤ ∑ i ∈ Finset.range n, ((Nat.nth r i : ℕ) : ℚ)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hcard hT
    by_cases hTne : T.Nonempty
    · set m := T.max' hTne with hmdef
      have hmT : m ∈ T := Finset.max'_mem T hTne
      have hrm : r m := hT m hmT
      have hle : ∀ x ∈ T, x ≤ m := fun x hx => Finset.le_max' T x hx
      have hsub : T ⊆ (Finset.range (m + 1)).filter r := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (hle x hx), hT x hx⟩
      have hcardle : T.card ≤ Nat.count r (m + 1) := by
        have h1 := Finset.card_le_card hsub
        have h2 : ((Finset.range (m + 1)).filter r).card = Nat.count r (m + 1) := by
          rw [Nat.count_eq_card_filter_range]
        rw [h2] at h1
        exact h1
      have hcount : Nat.count r (m + 1) = Nat.count r m + 1 :=
        Nat.count_succ_eq_succ_count hrm
      have hcardpos : 0 < n := by rw [← hcard]; exact Finset.card_pos.mpr hTne
      have hn1 : n - 1 ≤ Nat.count r m := by
        have hh := hcardle
        rw [hcard, hcount] at hh
        omega
      have hnth_le : Nat.nth r (n - 1) ≤ m := by
        have h0 : Nat.nth r (Nat.count r m) = m := Nat.nth_count hrm
        rw [← h0]
        exact Nat.nth_monotone hinf hn1
      have hnth_pos : 0 < Nat.nth r (n - 1) := hpos _ (Nat.nth_mem_of_infinite hinf (n - 1))
      have hinv : (m : ℚ)⁻¹ ≤ ((Nat.nth r (n - 1) : ℕ) : ℚ)⁻¹ := by
        have h1 : ((Nat.nth r (n - 1) : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hnth_le
        have h2 : (0 : ℚ) < ((Nat.nth r (n - 1) : ℕ) : ℚ) := by exact_mod_cast hnth_pos
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le h2 h1
      have hsplit : (m : ℚ)⁻¹ + ∑ p ∈ T.erase m, (p : ℚ)⁻¹ = ∑ p ∈ T, (p : ℚ)⁻¹ :=
        Finset.add_sum_erase T (fun p : ℕ => (p : ℚ)⁻¹) hmT
      have hcarderase : (T.erase m).card = n - 1 := by
        rw [Finset.card_erase_of_mem hmT, hcard]
      have hT' : ∀ p ∈ T.erase m, r p := fun p hp => hT p (Finset.mem_of_mem_erase hp)
      have ih' := ih (n - 1) (by omega) (T.erase m) hcarderase hT'
      have hrange : ∑ i ∈ Finset.range n, ((Nat.nth r i : ℕ) : ℚ)⁻¹
          = ∑ i ∈ Finset.range (n - 1), ((Nat.nth r i : ℕ) : ℚ)⁻¹
            + ((Nat.nth r (n - 1) : ℕ) : ℚ)⁻¹ := by
        have hn : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn]
        rw [Finset.sum_range_succ]
      rw [hrange, ← hsplit]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      rw [hTne]
      simp only [Finset.sum_empty]
      exact Finset.sum_nonneg (fun i _ => by positivity)
-- simp.AI include end: sum_inv_le_nth

-- simp.AI include begin: nth_values sha256=95c9d37b42be5c3ac34b418dba01950bd9d24d2281e0cd2b95daab119a1380d7
theorem nth_of_count (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

theorem nth_values :
    (Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧ Nat.nth Nat.Prime 2 = 5 ∧
      Nat.nth Nat.Prime 3 = 7 ∧ Nat.nth Nat.Prime 4 = 11 ∧ Nat.nth Nat.Prime 5 = 13 ∧
      Nat.nth Nat.Prime 6 = 17 ∧ Nat.nth Nat.Prime 7 = 19 ∧ Nat.nth Nat.Prime 8 = 23) ∧
    (Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 0 = 3 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 1 = 5 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 2 = 7 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 3 = 11 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 4 = 13 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 5 = 17 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 6 = 19 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 7 = 23 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 8 = 29 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 9 = 31 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 10 = 37 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 11 = 41 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 12 = 43 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 13 = 47 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 14 = 53) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    exact nth_of_count _ _ _ (by norm_num) (by decide)
-- simp.AI include end: nth_values

theorem sum_inv_prime_card_le_nine (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (hcard : T.card ≤ 9) : ∑ p ∈ T, (p : ℚ)⁻¹ < 3 / 2 := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hpos : ∀ x : ℕ, Nat.Prime x → 0 < x := fun x hx => hx.pos
  have h1 := sum_inv_le_nth Nat.Prime hinf hpos T.card T rfl hT
  have h2 : ∑ i ∈ Finset.range T.card, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 9, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  have h3 : ∑ i ∈ Finset.range 9, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ < 3 / 2 := by
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩ := nth_values.1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [v8, v7, v6, v5, v4, v3, v2, v1, v0]
    norm_num
  linarith
-- simp.AI include end: sum_inv_prime_card_le_nine

-- simp.AI include begin: sum_inv_odd_prime_card_le_fifteen sha256=03c8e6ed17d25a89fb284ba330608a42c1461295151003ac0403ab0d8e22e10a
-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
theorem sum_inv_odd_prime_card_le_fifteen (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card ≤ 15) :
    ∑ p ∈ T, (p : ℚ)⁻¹ < 6 / 5 := by
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hT' : ∀ p ∈ T, (Nat.Prime p ∧ p ≠ 2) := fun p hp => ⟨hT p hp, h2 p hp⟩
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos T.card T rfl hT'
  have h2le : ∑ i ∈ Finset.range T.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 15,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  have h3 : ∑ i ∈ Finset.range 15,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 6 / 5 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  linarith
-- simp.AI include end: sum_inv_odd_prime_card_le_fifteen

theorem no_two_element_side_card_six_to_nine (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) (hcardM : 6 ≤ M.primeFactors.card)
    (hcardMle : M.primeFactors.card ≤ 9) : False := by
  obtain ⟨q1, q2, hq1p, hq2p, hne, hNprod, hMsum⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcardN
  have hex : ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ 0 < r ∧ r < s ∧ M = r + s ∧ N = r * s := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨q1, q2, hq1p, hq2p, hq1p.pos, h, hMsum, hNprod⟩
    · exact ⟨q2, q1, hq2p, hq1p, hq2p.pos, h, by omega, by rw [hNprod, mul_comm]⟩
  obtain ⟨r, s, hrp, hsp, hr0, hrs, hMs, hNs⟩ := hex
  have hbound : (r : ℚ) < 2 * ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ :=
    small_prime_factor_bound M N r s hr0 hrs hMs hMN hNs hM hsqM
  have hT : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hSeq : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = (N : ℚ) / (M : ℚ) := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have : (0 : ℕ) < M := by omega
    exact_mod_cast this
  by_cases h2M : (2 : ℕ) ∈ M.primeFactors
  · have hS9 : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 3 / 2 :=
      sum_inv_prime_card_le_nine M.primeFactors hT hcardMle
    have h2dvdM : 2 ∣ M := (Nat.mem_primeFactors.mp h2M).2.1
    have hcop2N : Nat.Coprime 2 N := by
      have h1 : Nat.Coprime N 2 := hcop.symm.coprime_dvd_right h2dvdM
      exact h1.symm
    have hnot2N : ¬ (2 ∣ N) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2N
    have hr3 : 3 ≤ r := by
      rcases lt_or_ge r 3 with hlt | hge
      · have hrval : r = 2 := by
          have := hrp.two_le
          omega
        exact absurd (by rw [hNs, hrval]; exact dvd_mul_right 2 s) hnot2N
      · exact hge
    have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr3
    linarith
  · have h2' : ∀ p ∈ M.primeFactors, p ≠ 2 := by
      intro p hp hp2
      exact h2M (hp2 ▸ hp)
    have hb := sum_inv_odd_prime_card_le_fifteen M.primeFactors hT h2' (by omega)
    rcases lt_or_ge r 3 with hr3 | hr3
    · have hrval : r = 2 := by
        have := hrp.two_le
        omega
      have hs3 : 3 ≤ s := by omega
      have hge : (6 / 5 : ℚ) ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
        rw [hSeq, hNs, hMs, hrval]
        have hs3q : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
        have hden : (0 : ℚ) < 2 + (s : ℚ) := by linarith
        push_cast
        rw [le_div_iff₀ hden]
        nlinarith
      linarith
    · have hrq : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr3
      linarith
