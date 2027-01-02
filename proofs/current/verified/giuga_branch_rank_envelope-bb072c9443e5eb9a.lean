import Mathlib

-- Numeric kill criterion: card*(card+1) <= 15 + 4/(2 - S_K) for any envelope S_K < 2.

-- simp.AI include begin: giuga_branch_M_upper_of_recip_ceiling sha256=cbdc09882dba8c452cf7b9476c3ffb845fbc2d40dd9d4da3cd1a7e59a765799a
-- Upper bound bridge: any strict reciprocal ceiling S < 2 caps M by 4/(2-S).

-- simp.AI include begin: giuga_branch_recip_sum_bound sha256=078429da3265c8acec33a4af15055c114f1acf75a32ef89676000ec25fe18e95
theorem giuga_branch_recip_sum_bound (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = 2 - 4 / (M : ℚ) := by
  have hM0 : (M : ℚ) ≠ 0 := by
    have hpos : 0 < M := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)
  have hcast : ((∑ q ∈ M.primeFactors, M / q : ℕ) : ℚ)
      = ∑ q ∈ M.primeFactors, (M : ℚ) / (q : ℚ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hqpos : (0 : ℕ) < q := (Nat.prime_of_mem_primeFactors hq).pos
    exact Nat.cast_div (Nat.dvd_of_mem_primeFactors hq) (by positivity)
  have hdiv : (∑ q ∈ M.primeFactors, (M : ℚ) / (q : ℚ))
      = (M : ℚ) * ∑ q ∈ M.primeFactors, (q : ℚ)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by rw [div_eq_mul_inv])
  have hrhs : ((∑ q ∈ M.primeFactors, M / q : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
    rw [h, Nat.cast_sub (by omega : 4 ≤ 2 * M)]
    push_cast
    ring
  have hsum : (M : ℚ) * (∑ q ∈ M.primeFactors, (q : ℚ)⁻¹) = 2 * (M : ℚ) - 4 := by
    rw [← hdiv, ← hcast, hrhs]
  have h1 : (∑ q ∈ M.primeFactors, (q : ℚ)⁻¹) = (2 * (M : ℚ) - 4) / (M : ℚ) := by
    rw [eq_div_iff hM0, mul_comm]
    exact hsum
  rw [h1]
  field_simp
-- simp.AI include end: giuga_branch_recip_sum_bound
theorem giuga_branch_M_upper_of_recip_ceiling (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (S : ℚ) (hle : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) ≤ S) (hS2 : S < 2) :
    (M : ℚ) ≤ 4 / (2 - S) := by
  have hsum := giuga_branch_recip_sum_bound M hM hsq h
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hden : 0 < 2 - S := by linarith
  have h4 : (4 : ℚ) / (M : ℚ) = 2 - ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
    rw [hsum]; ring
  have h2 : 2 - S ≤ (4 : ℚ) / (M : ℚ) := by
    rw [h4]; linarith
  have hmul : (M : ℚ) * (2 - S) ≤ 4 := by
    have hstep := mul_le_mul_of_nonneg_left h2 (le_of_lt hMpos)
    have h4M : (M : ℚ) * ((4 : ℚ) / (M : ℚ)) = 4 := by field_simp
    linarith [hstep, h4M]
  rw [le_div_iff₀ hden]
  exact hmul
-- simp.AI include end: giuga_branch_M_upper_of_recip_ceiling

-- simp.AI include begin: giuga_profile_rank_bound sha256=1dfd4da3c362ee7c99ca414e4c8c52e22a32f22bb6a2a18bd2c59a5bbb7b307d
-- simp.AI include begin: giuga_defect_rank_lower_bound sha256=091a673c7b1e00eab518aa608c403422462bb230b91699156c2b996b44cdc70e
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
-- simp.AI include end: giuga_defect_rank_lower_bound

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
def invDiff (j : ℕ) : ℚ := (1 : ℚ) / (j : ℚ) - 1 / ((j : ℚ) + 1)

theorem rank_sum_pair (S : Finset ℕ) :
    (∑ p ∈ S, (S.filter (fun q => p ≤ q)).card) * 2 = S.card * (S.card + 1) := by
  have hprod1 : (∑ t ∈ S.product S, (if t.1 ≤ t.2 then (1 : ℕ) else 0))
      = ∑ p ∈ S, ∑ q ∈ S, (if p ≤ q then (1 : ℕ) else 0) :=
    Finset.sum_product S S (fun t : ℕ × ℕ => if t.1 ≤ t.2 then (1 : ℕ) else 0)
  have hprod2 : (∑ t ∈ S.product S, (if t.2 ≤ t.1 then (1 : ℕ) else 0))
      = ∑ p ∈ S, ∑ q ∈ S, (if q ≤ p then (1 : ℕ) else 0) :=
    Finset.sum_product S S (fun t : ℕ × ℕ => if t.2 ≤ t.1 then (1 : ℕ) else 0)
  have hA : (∑ p ∈ S, (S.filter (fun q => p ≤ q)).card)
      = ∑ p ∈ S, ∑ q ∈ S, (if p ≤ q then (1 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact Finset.card_filter (p := fun q => p ≤ q) (s := S)
  have hB : (∑ p ∈ S, (S.filter (fun q => q ≤ p)).card)
      = ∑ p ∈ S, ∑ q ∈ S, (if q ≤ p then (1 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact Finset.card_filter (p := fun q => q ≤ p) (s := S)
  have hBeq : (∑ p ∈ S, ∑ q ∈ S, (if q ≤ p then (1 : ℕ) else 0))
      = ∑ p ∈ S, ∑ q ∈ S, (if p ≤ q then (1 : ℕ) else 0) := by
    rw [Finset.sum_comm]
  have hterm : ∀ a b : ℕ,
      ((if a ≤ b then (1 : ℕ) else 0) + (if b ≤ a then (1 : ℕ) else 0))
      = 1 + (if a = b then (1 : ℕ) else 0) := by
    intro a b
    by_cases h1 : a ≤ b
    · by_cases h2 : b ≤ a
      · have heq : a = b := le_antisymm h1 h2
        simp [h1, h2, heq]
      · have hne : a ≠ b := by intro h; exact h2 (le_of_eq h.symm)
        simp [h1, h2, hne]
    · have hba : b ≤ a := le_of_lt (lt_of_not_ge h1)
      have hne : a ≠ b := by intro h; exact h1 (le_of_eq h)
      simp [h1, hba, hne]
  have hdiag : (∑ p ∈ S, ∑ q ∈ S, (if p = q then (1 : ℕ) else 0)) = S.card := by
    have hinner : ∀ a ∈ S, (∑ q ∈ S, (if a = q then (1 : ℕ) else 0)) = 1 := by
      intro a ha
      have hite := Finset.sum_ite_eq (s := S) (a := a) (b := fun _ : ℕ => (1 : ℕ))
      rw [hite]
      simp [ha]
    rw [Finset.sum_congr rfl hinner]
    simp
  have hsumN : (∑ p ∈ S, ∑ q ∈ S, (if p ≤ q then (1 : ℕ) else 0))
      + (∑ p ∈ S, ∑ q ∈ S, (if q ≤ p then (1 : ℕ) else 0)) = S.card * S.card + S.card := by
    rw [← Finset.sum_add_distrib]
    have inner : ∀ p ∈ S, (∑ q ∈ S, (if p ≤ q then (1 : ℕ) else 0))
        + (∑ q ∈ S, (if q ≤ p then (1 : ℕ) else 0))
        = ∑ q ∈ S, (1 + (if p = q then (1 : ℕ) else 0)) := by
      intro p hp
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      exact hterm p q
    rw [Finset.sum_congr rfl inner]
    have hsplit1 : (∑ p ∈ S, ∑ q ∈ S, (1 + (if p = q then (1 : ℕ) else 0)))
        = ∑ p ∈ S, ((∑ q ∈ S, (1 : ℕ)) + (∑ q ∈ S, (if p = q then (1 : ℕ) else 0))) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_add_distrib]
    rw [hsplit1, Finset.sum_add_distrib]
    have hconst : (∑ p ∈ S, ∑ q ∈ S, (1 : ℕ)) = S.card * S.card := by
      have hc : ∀ p ∈ S, (∑ q ∈ S, (1 : ℕ)) = S.card := by
        intro p hp
        simp
      rw [Finset.sum_congr rfl hc]
      simp
    rw [hconst, hdiag]
  have e1 : (∑ p ∈ S, (S.filter (fun q => p ≤ q)).card)
      + (∑ p ∈ S, (S.filter (fun q => q ≤ p)).card) = S.card * S.card + S.card := by
    rw [hA, hB]
    exact hsumN
  have e2 : (∑ p ∈ S, (S.filter (fun q => q ≤ p)).card)
      = (∑ p ∈ S, (S.filter (fun q => p ≤ q)).card) := by
    rw [hB, hBeq]
    exact hA.symm
  have hfin := e1
  rw [← e2] at hfin
  have hkk : S.card * S.card + S.card = S.card * (S.card + 1) := by ring
  rw [hkk] at hfin
  omega

theorem telescope_Q (n : ℕ) :
    ∑ i ∈ Finset.range n, ((1 : ℚ) / ((i : ℚ) + 1) - 1 / (((i : ℚ) + 1) + 1)) = 1 - 1 / ((n : ℚ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℚ) + 1 + 1) ≠ 0 := by positivity
    field_simp
    try ring

theorem sum_inv_diff_le_one (T : Finset ℕ) (hpos : ∀ j ∈ T, 1 ≤ j) :
    ∑ j ∈ T, invDiff j ≤ 1 := by
  set n := T.sup id with hn
  have hsub : T ⊆ (Finset.range n).image (fun i => i + 1) := by
    intro j hj
    have h1 := hpos j hj
    have h2 : j ≤ n := by
      rw [hn]
      exact Finset.le_sup (f := id) hj
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨j - 1, by omega, by omega⟩
  have hnonneg : ∀ x ∈ (Finset.range n).image (fun i => i + 1), x ∉ T →
      (0 : ℚ) ≤ invDiff x := by
    intro x hx hxT
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hkey : invDiff (i + 1) = 1 / ((i + 1 : ℕ) * ((i + 1 : ℕ) + 1)) := by
      simp only [invDiff]
      push_cast
      field_simp
      try ring
    rw [hkey]
    apply div_nonneg
    · norm_num
    · have h1 : (0 : ℚ) ≤ ((i + 1 : ℕ) : ℚ) := by positivity
      have h2 : (0 : ℚ) ≤ ((i + 1 : ℕ) : ℚ) + 1 := by positivity
      exact mul_nonneg h1 h2
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hinj : Set.InjOn (fun i : ℕ => i + 1) (↑(Finset.range n) : Set ℕ) := by
    intro i hi j hj hij
    exact Nat.succ.inj hij
  have himg : ∑ j ∈ (Finset.range n).image (fun i => i + 1), invDiff j
      = ∑ i ∈ Finset.range n, ((1 : ℚ) / ((i : ℚ) + 1) - 1 / (((i : ℚ) + 1) + 1)) := by
    have h := Finset.sum_image (s := Finset.range n) (g := fun i : ℕ => i + 1)
      (f := invDiff) hinj
    rw [h]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [invDiff]
    push_cast
    ring_nf
  rw [himg, telescope_Q n] at hle1
  have hpos2 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
  linarith

theorem term_inv_sq_odd (t : ℕ) (ht : 1 ≤ t) :
    (1 : ℚ) / (((2 * t + 1 : ℕ)) : ℚ) ^ 2
      ≤ (1 / 2) * invDiff t := by
  have hq : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have hB : (1 / 2 : ℚ) * invDiff t = 1 / (2 * (t : ℚ) * ((t : ℚ) + 1)) := by
    simp only [invDiff]
    have h1 : (t : ℚ) ≠ 0 := by positivity
    have h2 : (t : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    try ring
  rw [hB]
  have hBpos : (0 : ℚ) < 2 * (t : ℚ) * ((t : ℚ) + 1) := by
    have : (0 : ℚ) < (t : ℚ) := by linarith
    positivity
  have hBA : 2 * (t : ℚ) * ((t : ℚ) + 1) ≤ (((2 * t + 1 : ℕ)) : ℚ) ^ 2 := by
    push_cast
    nlinarith [hq]
  exact one_div_le_one_div_of_le hBpos hBA

theorem sum_inv_sq_odd_card (S : Finset ℕ) (hodd : ∀ p ∈ S, Odd p) (h3 : ∀ p ∈ S, 3 ≤ p) :
    ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / 2 := by
  set g : ℕ → ℕ := fun p => (p - 1) / 2 with hg
  have hstep : ∀ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 ≤ (1 / 2) * invDiff (g p) := by
    intro p hp
    obtain ⟨t, ht⟩ := hodd p hp
    have h3p := h3 p hp
    have hpe : p = 2 * t + 1 := by omega
    have hgp : g p = t := by
      simp only [hg]
      omega
    rw [hgp, hpe]
    exact term_inv_sq_odd t (by omega)
  have hinj : Set.InjOn g (↑S : Set ℕ) := by
    intro p hp q hq hpq
    obtain ⟨a, ha⟩ := hodd p hp
    obtain ⟨b, hb⟩ := hodd q hq
    have h1 : g p = a := by simp only [hg]; omega
    have h2 : g q = b := by simp only [hg]; omega
    rw [h1, h2] at hpq
    omega
  have hposg : ∀ j ∈ S.image g, 1 ≤ j := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨a, ha⟩ := hodd p hp
    have h3p := h3 p hp
    simp only [hg]
    omega
  have hbound := sum_inv_diff_le_one (S.image g) hposg
  have hsum1 : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2
      ≤ (1 / 2) * ∑ j ∈ S.image g, invDiff j := by
    calc ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2
        ≤ ∑ p ∈ S, (1 / 2) * invDiff (g p) := Finset.sum_le_sum hstep
      _ = (1 / 2) * ∑ p ∈ S, invDiff (g p) := by rw [Finset.mul_sum]
      _ = (1 / 2) * ∑ j ∈ S.image g, invDiff j := by
            congr 1
            have h := Finset.sum_image (s := S) (g := g) (f := invDiff) hinj
            exact h.symm
  calc ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2
      ≤ (1 / 2) * ∑ j ∈ S.image g, invDiff j := hsum1
    _ ≤ (1 / 2) * 1 := by
          apply mul_le_mul_of_nonneg_left hbound
          norm_num
    _ = 1 / 2 := by norm_num

theorem giuga_profile_rank_bound (M : ℕ) (hodd : Odd M) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4) :
    M.primeFactors.card * (M.primeFactors.card + 1) ≤ M + 15 := by
  have hoddp : ∀ p ∈ M.primeFactors, Odd p := by
    intro p hp
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h
      subst h
      exact hodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact hpr.odd_of_ne_two hp2
  have h3 : ∀ p ∈ M.primeFactors, 3 ≤ p := by
    intro p hp
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    obtain ⟨a, ha⟩ := hoddp p hp
    have := hpr.two_le
    omega
  have hS2 := sum_inv_sq_odd_card M.primeFactors hoddp h3
  have hle2 : ∑ p ∈ M.primeFactors, (M.primeFactors.filter (fun q => p ≤ q)).card
      ≤ ∑ p ∈ M.primeFactors, (M / p + 4) / p :=
    Finset.sum_le_sum (fun p hp => giuga_defect_rank_lower_bound M hM hsq hderiv p hp)
  have hQ1 : ((∑ p ∈ M.primeFactors, (M.primeFactors.filter (fun q => p ≤ q)).card) : ℚ)
      ≤ ∑ p ∈ M.primeFactors, (((M / p + 4) / p : ℕ) : ℚ) := by
    exact_mod_cast hle2
  have hQ2 : ∑ p ∈ M.primeFactors, (((M / p + 4) / p : ℕ) : ℚ)
      ≤ ∑ p ∈ M.primeFactors, (((M / p + 4 : ℕ) : ℚ) / (p : ℚ)) :=
    Finset.sum_le_sum (fun p hp => Nat.cast_div_le (α := ℚ))
  have hpt : ∀ p ∈ M.primeFactors,
      (((M / p + 4 : ℕ) : ℚ) / (p : ℚ))
        = (M : ℚ) * ((1 : ℚ) / (p : ℚ) ^ 2) + 4 * ((1 : ℚ) / (p : ℚ)) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hp0 : (0 : ℚ) < (p : ℚ) := by
      have hp2 : 2 ≤ p := hpr.two_le
      exact_mod_cast (show 0 < p by omega)
    have hpne : (p : ℚ) ≠ 0 := ne_of_gt hp0
    have hcast : ((M / p : ℕ) : ℚ) = (M : ℚ) / (p : ℚ) := Nat.cast_div hdvd hpne
    push_cast
    rw [hcast]
    field_simp
    try ring
  have hQ3 : ∑ p ∈ M.primeFactors, (((M / p + 4 : ℕ) : ℚ) / (p : ℚ))
      = (M : ℚ) * (∑ p ∈ M.primeFactors, (1 : ℚ) / (p : ℚ) ^ 2)
        + 4 * (∑ p ∈ M.primeFactors, (1 : ℚ) / (p : ℚ)) := by
    rw [Finset.sum_congr rfl hpt]
    rw [Finset.sum_add_distrib]
    rw [Finset.mul_sum, Finset.mul_sum]
  have hσ : ∑ p ∈ M.primeFactors, (1 : ℚ) / (p : ℚ) = ((2 * M - 4 : ℕ) : ℚ) / (M : ℚ) := by
    have h := inv_sum_eq_div M hM hsq
    rw [hderiv] at h
    simpa [one_div] using h
  have hsubq : ((2 * M - 4 : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ 2 * M)]
    push_cast
    ring
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hMne : (M : ℚ) ≠ 0 := ne_of_gt hMpos
  have hRHS : ∑ p ∈ M.primeFactors, (((M / p + 4 : ℕ) : ℚ) / (p : ℚ))
      ≤ (M : ℚ) / 2 + 8 - 16 / (M : ℚ) := by
    rw [hQ3]
    have h1 : (M : ℚ) * (∑ p ∈ M.primeFactors, (1 : ℚ) / (p : ℚ) ^ 2) ≤ (M : ℚ) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hS2 (le_of_lt hMpos)
    have h2 : 4 * (∑ p ∈ M.primeFactors, (1 : ℚ) / (p : ℚ))
        = 4 * (((2 * M - 4 : ℕ) : ℚ) / (M : ℚ)) := by rw [hσ]
    have h3 : 4 * (((2 * M - 4 : ℕ) : ℚ) / (M : ℚ)) = 8 - 16 / (M : ℚ) := by
      rw [hsubq]
      field_simp
      try ring
    linarith [h1, h2, h3]
  have hsum2 : (∑ p ∈ M.primeFactors, (M.primeFactors.filter (fun q => p ≤ q)).card) * 2
      = M.primeFactors.card * (M.primeFactors.card + 1) := rank_sum_pair M.primeFactors
  have hchain : ((∑ p ∈ M.primeFactors, (M.primeFactors.filter (fun q => p ≤ q)).card) : ℚ) * 2
      ≤ (M : ℚ) + 16 - 32 / (M : ℚ) := by
    have hdiv : 2 * (16 / (M : ℚ)) = 32 / (M : ℚ) := by
      field_simp
      norm_num
    linarith [hQ1, hQ2, hRHS, hdiv]
  have hcast2 : ((∑ p ∈ M.primeFactors, (M.primeFactors.filter (fun q => p ≤ q)).card) : ℚ) * 2
      = ((M.primeFactors.card * (M.primeFactors.card + 1) : ℕ) : ℚ) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) (rank_sum_pair M.primeFactors)
    push_cast at h ⊢
    exact h
  have hlt : ((M.primeFactors.card * (M.primeFactors.card + 1) : ℕ) : ℚ) < (M : ℚ) + 16 := by
    have h := hchain
    rw [hcast2] at h
    have hp32 : (0 : ℚ) < 32 / (M : ℚ) := by positivity
    linarith [h, hp32]
  have hnat : M.primeFactors.card * (M.primeFactors.card + 1) < M + 16 := by
    have h2 : ((M.primeFactors.card * (M.primeFactors.card + 1) : ℕ) : ℚ)
        < ((M + 16 : ℕ) : ℚ) := by
      push_cast
      push_cast at hlt
      exact hlt
    exact_mod_cast h2
  omega
-- simp.AI include end: giuga_profile_rank_bound

-- simp.AI include begin: sum_inv_odd_prime_envelope sha256=146023e02d2c68d4ef2674de6fbc8069f050ca53dc3f20767ddd475ea4bee525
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

theorem sum_inv_odd_prime_envelope (K : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card ≤ K) :
    ∑ p ∈ T, (p : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hT' : ∀ p ∈ T, (Nat.Prime p ∧ p ≠ 2) := fun p hp => ⟨hT p hp, h2 p hp⟩
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos T.card T rfl hT'
  have h2le : ∑ i ∈ Finset.range T.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range K,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  linarith
-- simp.AI include end: sum_inv_odd_prime_envelope
theorem giuga_branch_rank_envelope (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (K : ℕ) (hK : M.primeFactors.card ≤ K)
    (hS : (∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) < 2) :
    (M.primeFactors.card : ℚ) * (M.primeFactors.card + 1) ≤
      15 + 4 / (2 - ∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) := by
  have hnot2 : ¬ (2 ∣ M) := by
    intro hd
    rcases hd with ⟨m, hm⟩
    rcases hodd with ⟨k, hk⟩
    omega
  have hT : ∀ p ∈ M.primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have h2 : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hpe
    apply hnot2
    rw [hpe] at hp
    exact Nat.dvd_of_mem_primeFactors hp
  have henv : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) ≤
      ∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    sum_inv_odd_prime_envelope K M.primeFactors hT h2 hK
  have hub := giuga_branch_M_upper_of_recip_ceiling M hM hsq h
      (∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) henv hS
  have hrank := giuga_profile_rank_bound M hodd hsq hM h
  have hrankq : (M.primeFactors.card : ℚ) * (M.primeFactors.card + 1) ≤ (M : ℚ) + 15 := by
    have hcast : ((M.primeFactors.card * (M.primeFactors.card + 1) : ℕ) : ℚ)
        ≤ ((M + 15 : ℕ) : ℚ) := by exact_mod_cast hrank
    push_cast at hcast
    linarith
  linarith
