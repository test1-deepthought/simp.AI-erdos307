-- giuga_defect_rank_lower_bound : order-indexed lower bound on the defect t_p = (M/p+4)/p
-- Because t is strictly antitone and each t q is a positive integer, the number of
-- prime factors q of M with p <= q is at most t p.

-- simp.AI include begin: giuga_profile_antitone sha256=440e7ec4d07a75b315ca0a5b9377589d41f7b4bf123b5f595001deb658e70213
-- giuga_profile_antitone : strict antitonicity of the defect profile t_p = (M/p+4)/p
theorem giuga_prime_dvd_cofactor_plus_four (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hp : p ∈ M.primeFactors)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    p ∣ (M / p + 4) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hMxp : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
  set T := ∑ q ∈ M.primeFactors.erase p, M / q with hTdef
  have hsplit : M / p + T = 2 * M - 4 := by
    rw [hTdef]
    rw [Finset.add_sum_erase M.primeFactors (fun q => M / q) hp]
    exact h
  have hT_dvd : p ∣ T := by
    rw [hTdef]
    apply Finset.dvd_sum
    intro q hq
    have hqmem : q ∈ M.primeFactors := Finset.mem_of_mem_erase hq
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hqmem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hqmem).2.1
    have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hcop : Nat.Coprime q p := (Nat.coprime_primes hq_prime hp_prime).mpr hqne
    have hqX : q ∣ M / p := by
      have hmul : q ∣ p * (M / p) := by rw [hMxp]; exact hq_dvd
      exact hcop.dvd_of_dvd_mul_left hmul
    refine ⟨(M / p) / q, ?_⟩
    conv_lhs => rw [← hMxp]
    exact Nat.mul_div_assoc p hqX
  have hp_2M : p ∣ 2 * M := by
    obtain ⟨k, hk⟩ := hp_dvd
    exact ⟨2 * k, by rw [hk]; ring⟩
  have hsub : p ∣ (2 * M - T) := Nat.dvd_sub hp_2M hT_dvd
  have h4 : 2 * M - 4 + 4 = 2 * M := Nat.sub_add_cancel (show 4 ≤ 2 * M by omega)
  have haT : (M / p + 4) + T = 2 * M := by
    calc (M / p + 4) + T = (M / p + T) + 4 := by ring
      _ = (2 * M - 4) + 4 := by rw [hsplit]
      _ = 2 * M := h4
  have heq2 : M / p + 4 = 2 * M - T := by
    rw [← haT, Nat.add_sub_cancel_right]
  rw [heq2]
  exact hsub

theorem giuga_prime_dvd_cofactor_add_four (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    ∀ p ∈ M.primeFactors, p ∣ (M / p + 4) := by
  intro p hp
  exact giuga_prime_dvd_cofactor_plus_four M p hM hsq hp hderiv

theorem giuga_profile_antitone (M p q : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) (hq : q ∈ M.primeFactors) (hpq : p < q) :
    (M / q + 4) / q < (M / p + 4) / p := by
  have hpdiv : p ∣ (M / p + 4) :=
    giuga_prime_dvd_cofactor_add_four M hsq hM hderiv p hp
  have hqdiv : q ∣ (M / q + 4) :=
    giuga_prime_dvd_cofactor_add_four M hsq hM hderiv q hq
  have hptp : p * ((M / p + 4) / p) = M / p + 4 := by
    rw [mul_comm]; exact Nat.div_mul_cancel hpdiv
  have hqtq : q * ((M / q + 4) / q) = M / q + 4 := by
    rw [mul_comm]; exact Nat.div_mul_cancel hqdiv
  have hp2 : 0 < p :=
    lt_of_lt_of_le (by norm_num) (Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp))
  have hle : M / q + 4 ≤ M / p + 4 :=
    Nat.add_le_add_right (Nat.div_le_div_left hpq.le hp2) 4
  have htqpos : 0 < (M / q + 4) / q := by
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    rw [h0, mul_zero] at hqtq
    exact absurd hqtq.symm (Nat.succ_ne_zero (M / q + 3))
  have hA : (p + 1) * ((M / q + 4) / q) ≤ q * ((M / q + 4) / q) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpq)
  have hB : q * ((M / q + 4) / q) ≤ p * ((M / p + 4) / p) := by
    rw [hqtq, hptp]; exact hle
  have hchain : (p + 1) * ((M / q + 4) / q) ≤ p * ((M / p + 4) / p) :=
    le_trans hA hB
  have hexp : (p + 1) * ((M / q + 4) / q) =
      p * ((M / q + 4) / q) + (M / q + 4) / q := by ring
  rw [hexp] at hchain
  exact Nat.lt_of_mul_lt_mul_left
    (lt_of_lt_of_le (Nat.lt_add_of_pos_right htqpos) hchain)
-- simp.AI include end: giuga_profile_antitone

-- simp.AI include begin: giuga_prime_dvd_cofactor_add_four sha256=132ba86bff4cebf54a85569c5ce730c58ee5344b09b1d443e92a150a4fbf10b9
-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
-- simp.AI include end: giuga_prime_dvd_cofactor_add_four

theorem giuga_defect_rank_lower_bound (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4)
    (p : ℕ) (hp : p ∈ M.primeFactors) :
    (M.primeFactors.filter (fun q => p ≤ q)).card ≤ (M / p + 4) / p := by
  set f : Finset ℕ := M.primeFactors.filter (fun q => p ≤ q) with hf
  set t : ℕ → ℕ := fun q => (M / q + 4) / q with ht
  have hqpos : ∀ q ∈ M.primeFactors, 1 ≤ t q := by
    intro q hq
    have hdvd : q ∣ M / q + 4 := giuga_prime_dvd_cofactor_add_four M hsq hM hderiv q hq
    have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hq2 : 0 < q := hqprime.pos
    have hpos : 0 < M / q + 4 :=
      lt_of_lt_of_le (by norm_num : (0:ℕ) < 4) (Nat.le_add_left 4 (M / q))
    have hle : q ≤ M / q + 4 := Nat.le_of_dvd hpos hdvd
    show 1 ≤ (M / q + 4) / q
    rw [Nat.le_div_iff_mul_le hq2]
    simpa using hle
  have hftp : ∀ q ∈ f, t q ≤ t p := by
    intro q hq
    obtain ⟨hqm, hpq⟩ := Finset.mem_filter.mp hq
    rcases lt_or_ge p q with hlt | hge
    · show (M / q + 4) / q ≤ (M / p + 4) / p
      exact le_of_lt (giuga_profile_antitone M p q hM hsq hderiv hp hqm hlt)
    · have hqp : q = p := le_antisymm hge hpq
      simpa [hqp]
  have hinj : Set.InjOn t (f : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a ∈ f := Finset.mem_coe.mp ha
    have hb' : b ∈ f := Finset.mem_coe.mp hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ham, _⟩ := Finset.mem_filter.mp ha'
      obtain ⟨hbm, _⟩ := Finset.mem_filter.mp hb'
      have h1 : t b < t a := by
        show (M / b + 4) / b < (M / a + 4) / a
        exact giuga_profile_antitone M a b hM hsq hderiv ham hbm hlt
      rw [hab] at h1
      exact lt_irrefl _ h1
    · obtain ⟨ham, _⟩ := Finset.mem_filter.mp ha'
      obtain ⟨hbm, _⟩ := Finset.mem_filter.mp hb'
      have h1 : t a < t b := by
        show (M / a + 4) / a < (M / b + 4) / b
        exact giuga_profile_antitone M b a hM hsq hderiv hbm ham hgt
      rw [hab] at h1
      exact lt_irrefl _ h1
  have hsub : f.image t ⊆ Finset.Icc 1 (t p) := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨hqpos q (Finset.mem_filter.mp hq).1, hftp q hq⟩
  have h1 : f.card = (f.image t).card := (Finset.card_image_of_injOn hinj).symm
  have h2 : (f.image t).card ≤ (Finset.Icc 1 (t p)).card := Finset.card_le_card hsub
  have h3 : 1 ≤ t p := hqpos p hp
  have h4 : (Finset.Icc 1 (t p)).card = t p := by
    rw [Nat.card_Icc]
    omega
  have h5 : f.card ≤ t p := by omega
  simpa [ht] using h5
