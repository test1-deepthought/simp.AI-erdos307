import Mathlib

-- dependencies follow

-- simp.AI include begin: giuga_branch_card_ge_1412 sha256=e383bdc8b43bb473e69df190e01aeec9126e3b67ba560e8ae283342ca8482b34
-- simp.AI include begin: giuga_branch_card_gt_of_envelope sha256=08c765bc85341506835033502cdedd53d0880d52435b7f024680ed9a3701ff72
-- giuga_branch_card_gt_of_envelope: envelope squeeze corollary

-- simp.AI include begin: giuga_branch_rank_envelope sha256=bb072c9443e5eb9ac1a791a4cc4043a128d0b96f031a7ec2788777421276d62d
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
-- simp.AI include end: giuga_branch_rank_envelope

-- simp.AI include begin: giuga_branch_card_ge_990 sha256=6f4de4d491514b880f6bd1483a2a12a71cdf669d1d02bc8bf51edfb0ca8069be
-- simp.AI include begin: giuga_branch_card_ge_989 sha256=5ede23db018ff3469b08efc9d9e6e58940c19551621430ad16215dd9090ede7e
set_option maxRecDepth 400000
set_option maxHeartbeats 3000000

-- simp.AI include begin: sum_inv_odd_prime_envelope sha256=146023e02d2c68d4ef2674de6fbc8069f050ca53dc3f20767ddd475ea4bee525
-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
set_option maxHeartbeats 100000000

-- simp.AI include begin: sum_inv_odd_prime_range_138_lt sha256=5d997241d9d43f93ec371b0667ff01f03be8eeb552c206b2e7514b872655122a
theorem nth_of_count_138 (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

set_option maxRecDepth 200000 in set_option maxHeartbeats 3000000 in
theorem sum_inv_odd_prime_range_138_lt :
    ∑ i ∈ Finset.range 138,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 5 / 3 - 4 / ((3 : ℚ) ^ 78) := by
  have e0 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 0 = 3 :=
    nth_of_count_138 _ 0 3 (by norm_num) (by decide)
  have e1 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1 = 5 :=
    nth_of_count_138 _ 1 5 (by norm_num) (by decide)
  have e2 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 2 = 7 :=
    nth_of_count_138 _ 2 7 (by norm_num) (by decide)
  have e3 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 3 = 11 :=
    nth_of_count_138 _ 3 11 (by norm_num) (by decide)
  have e4 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 4 = 13 :=
    nth_of_count_138 _ 4 13 (by norm_num) (by decide)
  have e5 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 5 = 17 :=
    nth_of_count_138 _ 5 17 (by norm_num) (by decide)
  have e6 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 6 = 19 :=
    nth_of_count_138 _ 6 19 (by norm_num) (by decide)
  have e7 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 7 = 23 :=
    nth_of_count_138 _ 7 23 (by norm_num) (by decide)
  have e8 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 8 = 29 :=
    nth_of_count_138 _ 8 29 (by norm_num) (by decide)
  have e9 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 9 = 31 :=
    nth_of_count_138 _ 9 31 (by norm_num) (by decide)
  have e10 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 10 = 37 :=
    nth_of_count_138 _ 10 37 (by norm_num) (by decide)
  have e11 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11 = 41 :=
    nth_of_count_138 _ 11 41 (by norm_num) (by decide)
  have e12 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 12 = 43 :=
    nth_of_count_138 _ 12 43 (by norm_num) (by decide)
  have e13 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 13 = 47 :=
    nth_of_count_138 _ 13 47 (by norm_num) (by decide)
  have e14 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 14 = 53 :=
    nth_of_count_138 _ 14 53 (by norm_num) (by decide)
  have e15 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 15 = 59 :=
    nth_of_count_138 _ 15 59 (by norm_num) (by decide)
  have e16 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 16 = 61 :=
    nth_of_count_138 _ 16 61 (by norm_num) (by decide)
  have e17 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 17 = 67 :=
    nth_of_count_138 _ 17 67 (by norm_num) (by decide)
  have e18 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 18 = 71 :=
    nth_of_count_138 _ 18 71 (by norm_num) (by decide)
  have e19 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 19 = 73 :=
    nth_of_count_138 _ 19 73 (by norm_num) (by decide)
  have e20 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 20 = 79 :=
    nth_of_count_138 _ 20 79 (by norm_num) (by decide)
  have e21 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 21 = 83 :=
    nth_of_count_138 _ 21 83 (by norm_num) (by decide)
  have e22 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 22 = 89 :=
    nth_of_count_138 _ 22 89 (by norm_num) (by decide)
  have e23 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 23 = 97 :=
    nth_of_count_138 _ 23 97 (by norm_num) (by decide)
  have e24 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 24 = 101 :=
    nth_of_count_138 _ 24 101 (by norm_num) (by decide)
  have e25 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 25 = 103 :=
    nth_of_count_138 _ 25 103 (by norm_num) (by decide)
  have e26 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 26 = 107 :=
    nth_of_count_138 _ 26 107 (by norm_num) (by decide)
  have e27 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 27 = 109 :=
    nth_of_count_138 _ 27 109 (by norm_num) (by decide)
  have e28 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 28 = 113 :=
    nth_of_count_138 _ 28 113 (by norm_num) (by decide)
  have e29 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 29 = 127 :=
    nth_of_count_138 _ 29 127 (by norm_num) (by decide)
  have e30 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 30 = 131 :=
    nth_of_count_138 _ 30 131 (by norm_num) (by decide)
  have e31 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 31 = 137 :=
    nth_of_count_138 _ 31 137 (by norm_num) (by decide)
  have e32 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 32 = 139 :=
    nth_of_count_138 _ 32 139 (by norm_num) (by decide)
  have e33 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 33 = 149 :=
    nth_of_count_138 _ 33 149 (by norm_num) (by decide)
  have e34 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 34 = 151 :=
    nth_of_count_138 _ 34 151 (by norm_num) (by decide)
  have e35 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 35 = 157 :=
    nth_of_count_138 _ 35 157 (by norm_num) (by decide)
  have e36 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 36 = 163 :=
    nth_of_count_138 _ 36 163 (by norm_num) (by decide)
  have e37 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 37 = 167 :=
    nth_of_count_138 _ 37 167 (by norm_num) (by decide)
  have e38 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 38 = 173 :=
    nth_of_count_138 _ 38 173 (by norm_num) (by decide)
  have e39 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 39 = 179 :=
    nth_of_count_138 _ 39 179 (by norm_num) (by decide)
  have e40 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 40 = 181 :=
    nth_of_count_138 _ 40 181 (by norm_num) (by decide)
  have e41 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 41 = 191 :=
    nth_of_count_138 _ 41 191 (by norm_num) (by decide)
  have e42 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 42 = 193 :=
    nth_of_count_138 _ 42 193 (by norm_num) (by decide)
  have e43 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 43 = 197 :=
    nth_of_count_138 _ 43 197 (by norm_num) (by decide)
  have e44 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 44 = 199 :=
    nth_of_count_138 _ 44 199 (by norm_num) (by decide)
  have e45 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 45 = 211 :=
    nth_of_count_138 _ 45 211 (by norm_num) (by decide)
  have e46 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 46 = 223 :=
    nth_of_count_138 _ 46 223 (by norm_num) (by decide)
  have e47 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 47 = 227 :=
    nth_of_count_138 _ 47 227 (by norm_num) (by decide)
  have e48 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 48 = 229 :=
    nth_of_count_138 _ 48 229 (by norm_num) (by decide)
  have e49 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 49 = 233 :=
    nth_of_count_138 _ 49 233 (by norm_num) (by decide)
  have e50 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 50 = 239 :=
    nth_of_count_138 _ 50 239 (by norm_num) (by decide)
  have e51 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 51 = 241 :=
    nth_of_count_138 _ 51 241 (by norm_num) (by decide)
  have e52 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 52 = 251 :=
    nth_of_count_138 _ 52 251 (by norm_num) (by decide)
  have e53 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 53 = 257 :=
    nth_of_count_138 _ 53 257 (by norm_num) (by decide)
  have e54 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 54 = 263 :=
    nth_of_count_138 _ 54 263 (by norm_num) (by decide)
  have e55 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 55 = 269 :=
    nth_of_count_138 _ 55 269 (by norm_num) (by decide)
  have e56 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 56 = 271 :=
    nth_of_count_138 _ 56 271 (by norm_num) (by decide)
  have e57 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 57 = 277 :=
    nth_of_count_138 _ 57 277 (by norm_num) (by decide)
  have e58 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 58 = 281 :=
    nth_of_count_138 _ 58 281 (by norm_num) (by decide)
  have e59 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 59 = 283 :=
    nth_of_count_138 _ 59 283 (by norm_num) (by decide)
  have e60 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 60 = 293 :=
    nth_of_count_138 _ 60 293 (by norm_num) (by decide)
  have e61 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 61 = 307 :=
    nth_of_count_138 _ 61 307 (by norm_num) (by decide)
  have e62 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 62 = 311 :=
    nth_of_count_138 _ 62 311 (by norm_num) (by decide)
  have e63 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 63 = 313 :=
    nth_of_count_138 _ 63 313 (by norm_num) (by decide)
  have e64 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 64 = 317 :=
    nth_of_count_138 _ 64 317 (by norm_num) (by decide)
  have e65 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 65 = 331 :=
    nth_of_count_138 _ 65 331 (by norm_num) (by decide)
  have e66 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 66 = 337 :=
    nth_of_count_138 _ 66 337 (by norm_num) (by decide)
  have e67 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 67 = 347 :=
    nth_of_count_138 _ 67 347 (by norm_num) (by decide)
  have e68 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 68 = 349 :=
    nth_of_count_138 _ 68 349 (by norm_num) (by decide)
  have e69 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 69 = 353 :=
    nth_of_count_138 _ 69 353 (by norm_num) (by decide)
  have e70 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 70 = 359 :=
    nth_of_count_138 _ 70 359 (by norm_num) (by decide)
  have e71 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 71 = 367 :=
    nth_of_count_138 _ 71 367 (by norm_num) (by decide)
  have e72 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 72 = 373 :=
    nth_of_count_138 _ 72 373 (by norm_num) (by decide)
  have e73 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 73 = 379 :=
    nth_of_count_138 _ 73 379 (by norm_num) (by decide)
  have e74 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 74 = 383 :=
    nth_of_count_138 _ 74 383 (by norm_num) (by decide)
  have e75 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 75 = 389 :=
    nth_of_count_138 _ 75 389 (by norm_num) (by decide)
  have e76 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 76 = 397 :=
    nth_of_count_138 _ 76 397 (by norm_num) (by decide)
  have e77 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 77 = 401 :=
    nth_of_count_138 _ 77 401 (by norm_num) (by decide)
  have e78 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 78 = 409 :=
    nth_of_count_138 _ 78 409 (by norm_num) (by decide)
  have e79 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 79 = 419 :=
    nth_of_count_138 _ 79 419 (by norm_num) (by decide)
  have e80 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 80 = 421 :=
    nth_of_count_138 _ 80 421 (by norm_num) (by decide)
  have e81 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 81 = 431 :=
    nth_of_count_138 _ 81 431 (by norm_num) (by decide)
  have e82 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 82 = 433 :=
    nth_of_count_138 _ 82 433 (by norm_num) (by decide)
  have e83 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 83 = 439 :=
    nth_of_count_138 _ 83 439 (by norm_num) (by decide)
  have e84 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 84 = 443 :=
    nth_of_count_138 _ 84 443 (by norm_num) (by decide)
  have e85 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 85 = 449 :=
    nth_of_count_138 _ 85 449 (by norm_num) (by decide)
  have e86 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 86 = 457 :=
    nth_of_count_138 _ 86 457 (by norm_num) (by decide)
  have e87 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 87 = 461 :=
    nth_of_count_138 _ 87 461 (by norm_num) (by decide)
  have e88 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 88 = 463 :=
    nth_of_count_138 _ 88 463 (by norm_num) (by decide)
  have e89 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 89 = 467 :=
    nth_of_count_138 _ 89 467 (by norm_num) (by decide)
  have e90 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 90 = 479 :=
    nth_of_count_138 _ 90 479 (by norm_num) (by decide)
  have e91 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 91 = 487 :=
    nth_of_count_138 _ 91 487 (by norm_num) (by decide)
  have e92 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 92 = 491 :=
    nth_of_count_138 _ 92 491 (by norm_num) (by decide)
  have e93 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 93 = 499 :=
    nth_of_count_138 _ 93 499 (by norm_num) (by decide)
  have e94 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 94 = 503 :=
    nth_of_count_138 _ 94 503 (by norm_num) (by decide)
  have e95 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 95 = 509 :=
    nth_of_count_138 _ 95 509 (by norm_num) (by decide)
  have e96 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 96 = 521 :=
    nth_of_count_138 _ 96 521 (by norm_num) (by decide)
  have e97 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 97 = 523 :=
    nth_of_count_138 _ 97 523 (by norm_num) (by decide)
  have e98 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 98 = 541 :=
    nth_of_count_138 _ 98 541 (by norm_num) (by decide)
  have e99 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 99 = 547 :=
    nth_of_count_138 _ 99 547 (by norm_num) (by decide)
  have e100 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 100 = 557 :=
    nth_of_count_138 _ 100 557 (by norm_num) (by decide)
  have e101 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 101 = 563 :=
    nth_of_count_138 _ 101 563 (by norm_num) (by decide)
  have e102 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 102 = 569 :=
    nth_of_count_138 _ 102 569 (by norm_num) (by decide)
  have e103 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 103 = 571 :=
    nth_of_count_138 _ 103 571 (by norm_num) (by decide)
  have e104 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 104 = 577 :=
    nth_of_count_138 _ 104 577 (by norm_num) (by decide)
  have e105 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 105 = 587 :=
    nth_of_count_138 _ 105 587 (by norm_num) (by decide)
  have e106 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 106 = 593 :=
    nth_of_count_138 _ 106 593 (by norm_num) (by decide)
  have e107 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 107 = 599 :=
    nth_of_count_138 _ 107 599 (by norm_num) (by decide)
  have e108 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 108 = 601 :=
    nth_of_count_138 _ 108 601 (by norm_num) (by decide)
  have e109 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 109 = 607 :=
    nth_of_count_138 _ 109 607 (by norm_num) (by decide)
  have e110 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 110 = 613 :=
    nth_of_count_138 _ 110 613 (by norm_num) (by decide)
  have e111 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 111 = 617 :=
    nth_of_count_138 _ 111 617 (by norm_num) (by decide)
  have e112 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 112 = 619 :=
    nth_of_count_138 _ 112 619 (by norm_num) (by decide)
  have e113 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 113 = 631 :=
    nth_of_count_138 _ 113 631 (by norm_num) (by decide)
  have e114 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 114 = 641 :=
    nth_of_count_138 _ 114 641 (by norm_num) (by decide)
  have e115 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 115 = 643 :=
    nth_of_count_138 _ 115 643 (by norm_num) (by decide)
  have e116 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 116 = 647 :=
    nth_of_count_138 _ 116 647 (by norm_num) (by decide)
  have e117 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 117 = 653 :=
    nth_of_count_138 _ 117 653 (by norm_num) (by decide)
  have e118 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 118 = 659 :=
    nth_of_count_138 _ 118 659 (by norm_num) (by decide)
  have e119 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 119 = 661 :=
    nth_of_count_138 _ 119 661 (by norm_num) (by decide)
  have e120 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 120 = 673 :=
    nth_of_count_138 _ 120 673 (by norm_num) (by decide)
  have e121 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 121 = 677 :=
    nth_of_count_138 _ 121 677 (by norm_num) (by decide)
  have e122 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 122 = 683 :=
    nth_of_count_138 _ 122 683 (by norm_num) (by decide)
  have e123 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 123 = 691 :=
    nth_of_count_138 _ 123 691 (by norm_num) (by decide)
  have e124 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 124 = 701 :=
    nth_of_count_138 _ 124 701 (by norm_num) (by decide)
  have e125 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 125 = 709 :=
    nth_of_count_138 _ 125 709 (by norm_num) (by decide)
  have e126 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 126 = 719 :=
    nth_of_count_138 _ 126 719 (by norm_num) (by decide)
  have e127 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 127 = 727 :=
    nth_of_count_138 _ 127 727 (by norm_num) (by decide)
  have e128 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 128 = 733 :=
    nth_of_count_138 _ 128 733 (by norm_num) (by decide)
  have e129 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 129 = 739 :=
    nth_of_count_138 _ 129 739 (by norm_num) (by decide)
  have e130 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 130 = 743 :=
    nth_of_count_138 _ 130 743 (by norm_num) (by decide)
  have e131 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 131 = 751 :=
    nth_of_count_138 _ 131 751 (by norm_num) (by decide)
  have e132 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 132 = 757 :=
    nth_of_count_138 _ 132 757 (by norm_num) (by decide)
  have e133 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 133 = 761 :=
    nth_of_count_138 _ 133 761 (by norm_num) (by decide)
  have e134 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 134 = 769 :=
    nth_of_count_138 _ 134 769 (by norm_num) (by decide)
  have e135 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 135 = 773 :=
    nth_of_count_138 _ 135 773 (by norm_num) (by decide)
  have e136 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 136 = 787 :=
    nth_of_count_138 _ 136 787 (by norm_num) (by decide)
  have e137 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137 = 797 :=
    nth_of_count_138 _ 137 797 (by norm_num) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [e137, e136, e135, e134, e133, e132, e131, e130, e129, e128, e127, e126, e125,
      e124, e123, e122, e121, e120, e119, e118, e117, e116, e115, e114, e113, e112,
      e111, e110, e109, e108, e107, e106, e105, e104, e103, e102, e101, e100, e99, e98,
      e97, e96, e95, e94, e93, e92, e91, e90, e89, e88, e87, e86, e85, e84, e83, e82,
      e81, e80, e79, e78, e77, e76, e75, e74, e73, e72, e71, e70, e69, e68, e67, e66,
      e65, e64, e63, e62, e61, e60, e59, e58, e57, e56, e55, e54, e53, e52, e51, e50,
      e49, e48, e47, e46, e45, e44, e43, e42, e41, e40, e39, e38, e37, e36, e35, e34,
      e33, e32, e31, e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18,
      e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0]
  norm_num
-- simp.AI include end: sum_inv_odd_prime_range_138_lt
def spList : List ℕ := (List.range 85).map (fun i => i + 2)

def smallOK (n : ℕ) : Bool :=
  decide (2 ≤ n) && spList.all (fun p => decide (n % p ≠ 0 ∨ n = p))

def rfast (n : ℕ) : Prop :=
  (n ≤ 7411 ∧ smallOK n = true ∧ n ≠ 2) ∨ (7411 < n ∧ Nat.Prime n ∧ n ≠ 2)

instance rfastDecidable (n : ℕ) : Decidable (rfast n) := by
  unfold rfast
  infer_instance

theorem spList_bounds {p : ℕ} (hp : p ∈ spList) : 2 ≤ p ∧ p ≤ 86 := by
  unfold spList at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  omega

theorem spList_mem {p : ℕ} (h2 : 2 ≤ p) (h86 : p ≤ 86) : p ∈ spList := by
  unfold spList
  rw [List.mem_map]
  exact ⟨p - 2, List.mem_range.mpr (by omega), by omega⟩

theorem smallOK_of_prime {n : ℕ} (hn : Nat.Prime n) : smallOK n = true := by
  unfold smallOK
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  refine ⟨hn.two_le, ?_⟩
  intro p hp
  rw [decide_eq_true_iff]
  obtain ⟨hp2, hp86⟩ := spList_bounds hp
  by_cases hpn : n = p
  · exact Or.inr hpn
  · left
    intro hmod
    have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have h1 : p = 1 ∨ p = n := (Nat.dvd_prime hn).mp hdvd
    rcases h1 with h | h
    · omega
    · exact hpn h.symm

theorem prime_of_smallOK {n : ℕ} (hn : n ≤ 7411) (h : smallOK n = true) : Nat.Prime n := by
  rw [Nat.prime_def_lt]
  unfold smallOK at h
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  refine ⟨h2, ?_⟩
  have key : ∀ q : ℕ, 2 ≤ q → q ≤ 86 → q ∣ n → q ≠ n → False := by
    intro q hq2 hq86 hqdvd hqne
    have hmem : q ∈ spList := spList_mem hq2 hq86
    have hcond := hall q hmem
    rw [decide_eq_true_iff] at hcond
    rcases hcond with hmod | heq
    · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hqdvd)
    · exact hqne heq.symm
  intro m hmlt hmdvd
  by_contra hm1
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hmdvd
    have hzero : n = 0 := Nat.eq_zero_of_zero_dvd hmdvd
    omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 from hm1)
  have hpdm : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
  have pdvd : p ∣ n := dvd_trans hpdvd hmdvd
  have plt : p < n := lt_of_le_of_lt hpdm hmlt
  have hp2 : 2 ≤ p := hpprime.two_le
  by_cases hp86 : p ≤ 86
  · exact key p hp2 hp86 pdvd (by omega)
  · have hp87 : 87 ≤ p := by omega
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' pdvd
    have hdiv2 : 2 ≤ n / p := by
      have hpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) pdvd) hpprime.pos
      by_contra hlt
      have h1 : n / p = 1 := by omega
      rw [h1, mul_one] at hmul
      omega
    have hdiv86 : n / p ≤ 86 := by
      have hle : 87 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right (n / p) hp87
      rw [hmul] at hle
      omega
    obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd (show n / p ≠ 1 by omega)
    have hq2 : 2 ≤ q := hqprime.two_le
    have hqle : q ≤ n / p := Nat.le_of_dvd (by omega) hqdvd
    have hq86 : q ≤ 86 := le_trans hqle hdiv86
    have hqdn : q ∣ n := by
      obtain ⟨k, hk⟩ := hqdvd
      exact ⟨p * k, by rw [← hmul, hk]; ring⟩
    have hqne : q ≠ n := by
      have hlt : n / p < n := Nat.div_lt_self (by omega) hpprime.one_lt
      omega
    exact key q hq2 hq86 hqdn hqne

theorem rfast_iff (n : ℕ) : rfast n ↔ Nat.Prime n ∧ n ≠ 2 := by
  unfold rfast
  by_cases hn : n ≤ 7411
  · constructor
    · rintro (⟨_, h, hne⟩ | ⟨hgt, _⟩)
      · exact ⟨prime_of_smallOK hn h, hne⟩
      · omega
    · rintro ⟨hp, hne⟩
      exact Or.inl ⟨hn, smallOK_of_prime hp, hne⟩
  · constructor
    · rintro (⟨hle, _⟩ | ⟨_, hp, hne⟩)
      · omega
      · exact ⟨hp, hne⟩
    · rintro ⟨hp, hne⟩
      exact Or.inr ⟨by omega, hp, hne⟩

theorem goal_pred_inf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  rw [hset]
  exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)

theorem rfast_inf : (Set.ofPred rfast).Infinite := by
  have hset : Set.ofPred rfast = Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) := by
    ext n
    simp only [Set.mem_ofPred_eq]
    exact rfast_iff n
  rw [hset]
  exact goal_pred_inf

theorem count_eq_fast (a : ℕ) :
    Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) a = Nat.count rfast a := by
  induction a with
  | zero => rfl
  | succ n ih =>
      rw [Nat.count_succ, Nat.count_succ, ih]
      by_cases h : rfast n
      · rw [if_pos h, if_pos ((rfast_iff n).mp h)]
      · rw [if_neg h, if_neg (fun hh => h ((rfast_iff n).mpr hh))]

theorem nth_eq_fast (k : ℕ) :
    Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) k = Nat.nth rfast k := by
  apply le_antisymm
  · have h1 : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)
        (Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) k) ≤ k :=
      (Nat.count_le_iff_le_nth goal_pred_inf).mpr le_rfl
    rw [count_eq_fast] at h1
    exact (Nat.count_le_iff_le_nth rfast_inf).mp h1
  · have h1 : Nat.count rfast (Nat.nth rfast k) ≤ k :=
      (Nat.count_le_iff_le_nth rfast_inf).mpr le_rfl
    rw [← count_eq_fast] at h1
    exact (Nat.count_le_iff_le_nth goal_pred_inf).mp h1

noncomputable def opnth (i : ℕ) : ℕ := Nat.nth rfast i
noncomputable def invnth (i : ℕ) : ℚ := ((opnth i : ℕ) : ℚ)⁻¹

def blkA (j : ℕ) : ℕ :=
  match j with
  | 0 => 809 | 1 => 1151 | 2 => 1511 | 3 => 1889 | 4 => 2287 | 5 => 2687
  | _ => 809

def blkB (j : ℕ) : ℕ :=
  match j with
  | 0 => 3079 | 1 => 3907 | 2 => 4751 | 3 => 5639 | 4 => 6473
  | _ => 3079

theorem nth_fact (i m : ℕ) (hc : Nat.count rfast m = i) (hm : rfast m) : opnth i = m := by
  show Nat.nth rfast i = m
  rw [← hc]
  exact Nat.nth_count hm

theorem sum_nth_block_le (a len c : ℕ) (hc : 0 < c) (hca : c ≤ opnth a) :
    ∑ i ∈ Finset.range len, invnth (a + i) ≤ (len : ℚ) / c := by
  calc ∑ i ∈ Finset.range len, invnth (a + i)
      ≤ ∑ i ∈ Finset.range len, (c : ℚ)⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        have h1 : c ≤ opnth (a + i) :=
          le_trans hca (Nat.nth_monotone rfast_inf (by omega))
        have h2 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
        show ((opnth (a + i) : ℕ) : ℚ)⁻¹ ≤ (c : ℚ)⁻¹
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le h2 (by exact_mod_cast h1)
    _ = (len : ℚ) / c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem sum_range_split_blocks (f : ℕ → ℚ) (a c : ℕ) :
    ∀ m : ℕ, ∑ i ∈ Finset.range (a + c * m), f i
      = ∑ i ∈ Finset.range a, f i
        + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range c, f (a + c * j + i) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      have hA : a + c * (m + 1) = (a + c * m) + c := by ring
      rw [hA]
      rw [Finset.sum_range_add f (a + c * m) c, ih, Finset.sum_range_succ]
      rw [add_assoc]

theorem sum_inv_odd_prime_range_988_lt :
    ∑ i ∈ Finset.range 988,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 2 - 1 / 1000 := by
  have hconv : ∀ i : ℕ,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ = invnth i := by
    intro i
    show ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      = ((Nat.nth rfast i : ℕ) : ℚ)⁻¹
    rw [nth_eq_fast]
  have hgoalsum : ∑ i ∈ Finset.range 988,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      = ∑ i ∈ Finset.range 988, invnth i :=
    Finset.sum_congr rfl (fun i _ => hconv i)
  rw [hgoalsum]
  have e0 : opnth 138 = 809 := nth_fact 138 809 (by decide) (by decide)
  have e1 : opnth 188 = 1151 := nth_fact 188 1151 (by decide) (by decide)
  have e2 : opnth 238 = 1511 := nth_fact 238 1511 (by decide) (by decide)
  have e3 : opnth 288 = 1889 := nth_fact 288 1889 (by decide) (by decide)
  have e4 : opnth 338 = 2287 := nth_fact 338 2287 (by decide) (by decide)
  have e5 : opnth 388 = 2687 := nth_fact 388 2687 (by decide) (by decide)
  have e6 : opnth 438 = 3079 := nth_fact 438 3079 (by decide) (by decide)
  have e7 : opnth 538 = 3907 := nth_fact 538 3907 (by decide) (by decide)
  have e8 : opnth 638 = 4751 := nth_fact 638 4751 (by decide) (by decide)
  have e9 : opnth 738 = 5639 := nth_fact 738 5639 (by decide) (by decide)
  have e10 : opnth 838 = 6473 := nth_fact 838 6473 (by decide) (by decide)
  have e11 : opnth 938 = 7411 := nth_fact 938 7411 (by decide) (by decide)
  have hA : ∀ j : ℕ, j < 6 →
      ∑ i ∈ Finset.range 50, invnth (138 + 50 * j + i) ≤ (50 : ℚ) / blkA j := by
    intro j hj
    interval_cases j
    · simpa [blkA] using sum_nth_block_le 138 50 809 (by norm_num) (le_of_eq e0.symm)
    · simpa [blkA] using sum_nth_block_le 188 50 1151 (by norm_num) (le_of_eq e1.symm)
    · simpa [blkA] using sum_nth_block_le 238 50 1511 (by norm_num) (le_of_eq e2.symm)
    · simpa [blkA] using sum_nth_block_le 288 50 1889 (by norm_num) (le_of_eq e3.symm)
    · simpa [blkA] using sum_nth_block_le 338 50 2287 (by norm_num) (le_of_eq e4.symm)
    · simpa [blkA] using sum_nth_block_le 388 50 2687 (by norm_num) (le_of_eq e5.symm)
  have hB : ∀ j : ℕ, j < 5 →
      ∑ i ∈ Finset.range 100, invnth (438 + 100 * j + i) ≤ (100 : ℚ) / blkB j := by
    intro j hj
    interval_cases j
    · simpa [blkB] using sum_nth_block_le 438 100 3079 (by norm_num) (le_of_eq e6.symm)
    · simpa [blkB] using sum_nth_block_le 538 100 3907 (by norm_num) (le_of_eq e7.symm)
    · simpa [blkB] using sum_nth_block_le 638 100 4751 (by norm_num) (le_of_eq e8.symm)
    · simpa [blkB] using sum_nth_block_le 738 100 5639 (by norm_num) (le_of_eq e9.symm)
    · simpa [blkB] using sum_nth_block_le 838 100 6473 (by norm_num) (le_of_eq e10.symm)
  have hlast : ∑ i ∈ Finset.range 50, invnth (938 + i) ≤ (50 : ℚ) / 7411 :=
    sum_nth_block_le 938 50 7411 (by norm_num) (le_of_eq e11.symm)
  have hnumA : ∑ j ∈ Finset.range 6, (50 : ℚ) / blkA j
      = 50 / 809 + 50 / 1151 + 50 / 1511 + 50 / 1889 + 50 / 2287 + 50 / 2687 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, blkA]
    norm_num
  have hnumB : ∑ j ∈ Finset.range 5, (100 : ℚ) / blkB j
      = 100 / 3079 + 100 / 3907 + 100 / 4751 + 100 / 5639 + 100 / 6473 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, blkB]
    norm_num
  have hnum : (50 : ℚ) / 809 + 50 / 1151 + 50 / 1511 + 50 / 1889 + 50 / 2287 + 50 / 2687
      + 100 / 3079 + 100 / 3907 + 100 / 4751 + 100 / 5639 + 100 / 6473 + 50 / 7411
      < 2 - 1 / 1000 - 5 / 3 := by norm_num
  have h138 : ∑ i ∈ Finset.range 138, invnth i < 5 / 3 := by
    have h2 : ∑ i ∈ Finset.range 138,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
        = ∑ i ∈ Finset.range 138, invnth i :=
      Finset.sum_congr rfl (fun i _ => hconv i)
    rw [← h2]
    have h := sum_inv_odd_prime_range_138_lt
    have h0 : (0 : ℚ) < 4 / ((3 : ℚ) ^ 78) := by positivity
    linarith
  have houterA : ∑ j ∈ Finset.range 6, ∑ i ∈ Finset.range 50, invnth (138 + 50 * j + i)
      ≤ ∑ j ∈ Finset.range 6, (50 : ℚ) / blkA j :=
    Finset.sum_le_sum (fun j hj => hA j (Finset.mem_range.mp hj))
  have houterB : ∑ j ∈ Finset.range 5, ∑ i ∈ Finset.range 100, invnth (438 + 100 * j + i)
      ≤ ∑ j ∈ Finset.range 5, (100 : ℚ) / blkB j :=
    Finset.sum_le_sum (fun j hj => hB j (Finset.mem_range.mp hj))
  have t1 : ∑ i ∈ Finset.range 988, invnth i
      = ∑ i ∈ Finset.range 938, invnth i + ∑ i ∈ Finset.range 50, invnth (938 + i) := by
    have h := Finset.sum_range_add invnth 938 50
    have hj : (938 + 50 : ℕ) = 988 := by norm_num
    rw [hj] at h
    exact h
  have d1 := sum_range_split_blocks invnth 138 50 6
  have d2 := sum_range_split_blocks invnth 438 100 5
  have i1 : (138 + 50 * 6 : ℕ) = 438 := by norm_num
  have i2 : (438 + 100 * 5 : ℕ) = 938 := by norm_num
  rw [i1] at d1
  rw [i2] at d2
  rw [t1, d2, d1]
  linarith [h138, houterA, houterB, hlast, hnum, hnumA, hnumB]
-- simp.AI include end: sum_inv_odd_prime_range_988_lt

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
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

-- simp.AI include begin: not_deriv_two_mul_sub_four_card_le_fifteen sha256=1fd68c1e02a466194fce6d042a20ce81e58de16e287a3d43ad975f8e54123907
-- assembly

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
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
theorem not_deriv_two_mul_sub_four_card_le_fifteen (M : ℕ) (hsq : Squarefree M)
    (hodd : Odd M) (hcard2 : 2 ≤ M.primeFactors.card)
    (hcard15 : M.primeFactors.card ≤ 15) :
    (∑ p ∈ M.primeFactors, M / p) ≠ 2 * M - 4 := by
  intro h
  -- M is large: at least two distinct prime factors
  obtain ⟨p0, hp0, q0, hq0, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < M.primeFactors.card)
  have hp0p : Nat.Prime p0 := Nat.prime_of_mem_primeFactors hp0
  have hq0p : Nat.Prime q0 := Nat.prime_of_mem_primeFactors hq0
  have hp0d : p0 ∣ M := Nat.dvd_of_mem_primeFactors hp0
  have hq0d : q0 ∣ M := Nat.dvd_of_mem_primeFactors hq0
  have hcop : Nat.Coprime p0 q0 :=
    (Nat.coprime_primes hp0p hq0p).mpr hpq
  have hpqdvd : p0 * q0 ∣ M := hcop.mul_dvd_of_dvd_of_dvd hp0d hq0d
  have h3p : 3 ≤ p0 := by
    have h2 : p0 ≠ 2 := by
      intro h2; rw [h2] at hp0d
      obtain ⟨c, hc⟩ := hp0d
      obtain ⟨k, hk⟩ := hodd
      omega
    have := hp0p.two_le
    omega
  have h3q : 3 ≤ q0 := by
    have h2 : q0 ≠ 2 := by
      intro h2; rw [h2] at hq0d
      obtain ⟨c, hc⟩ := hq0d
      obtain ⟨k, hk⟩ := hodd
      omega
    have := hq0p.two_le
    omega
  have h9 : 9 ≤ p0 * q0 := Nat.mul_le_mul h3p h3q
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0, Nat.primeFactors_zero, Finset.card_empty] at hcard2
      omega
    · exact hpos
  have hM9 : 9 ≤ M := le_trans h9 (Nat.le_of_dvd hMpos hpqdvd)
  have hM2 : 2 ≤ M := by omega
  -- upper bound on the reciprocal sum
  have hodd2 : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hp2
    have hd : 2 ∣ M := by rw [← hp2]; exact Nat.dvd_of_mem_primeFactors hp
    obtain ⟨c, hc⟩ := hd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hupper : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 6 / 5 :=
    sum_inv_odd_prime_card_le_fifteen M.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) hodd2 hcard15
  -- exact value of the reciprocal sum
  have hS := inv_sum_eq_div M hM2 hsq
  have hval : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = 2 - 4 / (M : ℚ) := by
    rw [hS, h]
    have h4 : 4 ≤ 2 * M := by omega
    have hcast : ((2 * M - 4 : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
      rw [Nat.cast_sub h4]
      push_cast
      ring
    rw [hcast]
    have hMq : (M : ℚ) ≠ 0 := by
      have : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
      linarith
    field_simp
  have hM9q : (9 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM9
  have hlow : (6 : ℚ) / 5 < 2 - 4 / (M : ℚ) := by
    have hinv : (1 : ℚ) / (M : ℚ) ≤ (1 : ℚ) / 9 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 9) hM9q
    have hdiv : (4 : ℚ) / (M : ℚ) ≤ 4 / 9 := by
      rw [div_eq_mul_one_div (4 : ℚ) (M : ℚ), div_eq_mul_one_div (4 : ℚ) 9]
      linarith [hinv]
    linarith
  rw [hval] at hupper
  linarith
-- simp.AI include end: not_deriv_two_mul_sub_four_card_le_fifteen
theorem giuga_branch_card_ge_989 (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    989 ≤ M.primeFactors.card := by
  by_contra hlt
  push_neg at hlt
  have hT : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have h2ne : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hpe
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    rw [hpe] at hpdvd
    exact hodd.not_two_dvd_nat hpdvd
  have hcard988 : M.primeFactors.card ≤ 988 := by omega
  have hS : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 2 - 1 / 1000 :=
    lt_of_le_of_lt (sum_inv_odd_prime_envelope 988 M.primeFactors hT h2ne hcard988)
      sum_inv_odd_prime_range_988_lt
  have hinv := inv_sum_eq_div M hM hsq
  have hval : ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / (M : ℚ) < 2 - 1 / 1000 := by
    rw [← hinv]
    exact hS
  rw [h] at hval
  have hnum : ((2 * M - 4 : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
    have h4 : 4 ≤ 2 * M := by omega
    rw [Nat.cast_sub h4]
    push_cast
    ring
  rw [hnum] at hval
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have h0 : 0 < M := by omega
    exact_mod_cast h0
  rw [div_lt_iff₀ hMpos] at hval
  have hMltq : (M : ℚ) < 4000 := by linarith
  have hMlt : M < 4000 := by exact_mod_cast hMltq
  have h3le : ∀ p ∈ M.primeFactors, 3 ≤ p := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
    have hne : p ≠ 2 := h2ne p hp
    omega
  have hMge : 3 ^ M.primeFactors.card ≤ M := by
    calc 3 ^ M.primeFactors.card = ∏ _p ∈ M.primeFactors, 3 := by
          rw [Finset.prod_const]
      _ ≤ ∏ p ∈ M.primeFactors, p :=
          Finset.prod_le_prod (f := fun _p => 3) (g := fun p => p) (fun p hp => h3le p hp)
      _ = M := (prod_primeFactors_squarefree M hsq).symm
  have hcard15 : M.primeFactors.card ≤ 15 := by
    by_contra h4
    push_neg at h4
    have hpow : 3 ^ 16 ≤ 3 ^ M.primeFactors.card :=
      Nat.pow_le_pow_right (by norm_num) h4
    have h16 : (3 : ℕ) ^ 16 = 43046721 := by norm_num
    omega
  have hcard1 : 0 < M.primeFactors.card := by
    have hne : M.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    exact Finset.card_pos.mpr hne
  have hne1 : M.primeFactors.card ≠ 1 := by
    intro hc
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hpp : Nat.Prime p := by
      have hmem : p ∈ M.primeFactors := by rw [hp]; simp
      exact (Nat.mem_primeFactors.mp hmem).1
    have hMp : M = p := by
      have h1 := prod_primeFactors_squarefree M hsq
      rw [hp] at h1
      simpa using h1
    have hsum1 : ∑ q ∈ M.primeFactors, M / q = M / p := by
      rw [hp]
      simp
    rw [hsum1, hMp, Nat.div_self hpp.pos] at h
    omega
  have hcard2 : 2 ≤ M.primeFactors.card := by omega
  exact not_deriv_two_mul_sub_four_card_le_fifteen M hsq hodd hcard2 hcard15 h
-- simp.AI include end: giuga_branch_card_ge_989

-- simp.AI include begin: even_card_of_odd_deriv_two_mul_sub_four sha256=73d9b56b6120eb7fe060f582456579c10378a5b9a379891893905d1ac037a37c
-- assembly

-- simp.AI include begin: odd_sum_div_odd_iff_card sha256=6f73e33a36ad96d2a3a50840c1b8452ad31f362b77a49ed1862889144d75750e
theorem odd_sum_div_odd_iff_card (N : ℕ) (hN : Odd N) :
    Odd (∑ q ∈ N.primeFactors, N / q) ↔ Odd N.primeFactors.card := by
  have hfilter : N.primeFactors.filter (fun q => Odd (N / q)) = N.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
    exact (Nat.odd_mul.mp hoddmul).2
  have h := Finset.odd_sum_iff_odd_card_odd (s := N.primeFactors) (f := fun q => N / q)
  simpa [hfilter] using h
-- simp.AI include end: odd_sum_div_odd_iff_card
theorem even_card_of_odd_deriv_two_mul_sub_four (M : ℕ) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : Even M.primeFactors.card := by
  have hD : ¬ Odd (∑ q ∈ M.primeFactors, M / q) := by
    rw [h]
    rintro ⟨k, hk⟩
    omega
  have hiff : Odd (∑ q ∈ M.primeFactors, M / q) ↔ Odd M.primeFactors.card :=
    odd_sum_div_odd_iff_card M hodd
  have hnot : ¬ Odd M.primeFactors.card := fun hc => hD (hiff.mpr hc)
  exact Nat.not_odd_iff_even.mp hnot
-- simp.AI include end: even_card_of_odd_deriv_two_mul_sub_four

theorem giuga_branch_card_ge_990 (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    990 ≤ M.primeFactors.card := by
  have h1 := giuga_branch_card_ge_989 M hsq hM hodd h
  obtain ⟨t, ht⟩ := even_card_of_odd_deriv_two_mul_sub_four M hodd h
  omega
-- simp.AI include end: giuga_branch_card_ge_990

theorem giuga_branch_card_gt_of_envelope (M K : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hK : M.primeFactors.card ≤ K)
    (hS : (∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) < 2 - 4 / 981075) :
    K < M.primeFactors.card := by
  exfalso
  set S : ℚ := ∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ with hSdef
  have hlt2 : S < 2 := by
    have h1 : (2 : ℚ) - 4 / 981075 < 2 := by norm_num
    rw [hSdef]; linarith
  have henv := giuga_branch_rank_envelope M hM hsq hodd h K hK (by rw [← hSdef]; exact hlt2)
  have hcard := giuga_branch_card_ge_990 M hsq hM hodd h
  have hpos : (0 : ℚ) < 2 - S := by linarith
  have h4 : 4 / (2 - S) < 981075 := by
    rw [div_lt_iff₀ hpos]
    have h2 : (4 : ℚ) / 981075 < 2 - S := by linarith
    have hmul := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 981075)
    have h3 : (981075 : ℚ) * (4 / 981075) = 4 := by norm_num
    linarith
  have hquad : (990 : ℚ) * 991 ≤ (M.primeFactors.card : ℚ) * (M.primeFactors.card + 1) := by
    have hc : (990 : ℚ) ≤ (M.primeFactors.card : ℚ) := by exact_mod_cast hcard
    have hc1 : ((M.primeFactors.card : ℚ) + 1) = ((M.primeFactors.card + 1 : ℕ) : ℚ) := by
      push_cast; ring
    have hprod : (0 : ℚ) ≤ ((M.primeFactors.card : ℚ) - 990) * ((M.primeFactors.card : ℚ) + 991) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]
  have : (981090 : ℚ) = 990 * 991 := by norm_num
  linarith
-- simp.AI include end: giuga_branch_card_gt_of_envelope

-- simp.AI include begin: sum_inv_odd_prime_range_1411_lt sha256=ad15c52117ae64badcfb4a732eef8d401af048459c680fccee5d60531f54ee83
set_option maxHeartbeats 30000000

def spList2 : List ℕ := (List.range 107).map (fun i => i + 2)

def smallOK2 (n : ℕ) : Bool :=
  decide (2 ≤ n) && spList2.all (fun p => decide (n % p ≠ 0 ∨ n = p))

def rfast2 (n : ℕ) : Prop :=
  (n ≤ 11789 ∧ smallOK2 n = true ∧ n ≠ 2) ∨ (11789 < n ∧ Nat.Prime n ∧ n ≠ 2)

instance rfast2Decidable (n : ℕ) : Decidable (rfast2 n) := by
  unfold rfast2
  infer_instance

theorem spList2_bounds {p : ℕ} (hp : p ∈ spList2) : 2 ≤ p ∧ p ≤ 108 := by
  unfold spList2 at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  omega

theorem spList2_mem {p : ℕ} (h2 : 2 ≤ p) (h108 : p ≤ 108) : p ∈ spList2 := by
  unfold spList2
  rw [List.mem_map]
  exact ⟨p - 2, List.mem_range.mpr (by omega), by omega⟩

theorem smallOK2_of_prime {n : ℕ} (hn : Nat.Prime n) : smallOK2 n = true := by
  unfold smallOK2
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  refine ⟨hn.two_le, ?_⟩
  intro p hp
  rw [decide_eq_true_iff]
  obtain ⟨hp2, hp108⟩ := spList2_bounds hp
  by_cases hpn : n = p
  · exact Or.inr hpn
  · left
    intro hmod
    have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have h1 : p = 1 ∨ p = n := (Nat.dvd_prime hn).mp hdvd
    rcases h1 with h | h
    · omega
    · exact hpn h.symm

theorem prime_of_smallOK2 {n : ℕ} (hn : n ≤ 11789) (h : smallOK2 n = true) : Nat.Prime n := by
  rw [Nat.prime_def_lt]
  unfold smallOK2 at h
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  refine ⟨h2, ?_⟩
  have key : ∀ q : ℕ, 2 ≤ q → q ≤ 108 → q ∣ n → q ≠ n → False := by
    intro q hq2 hq108 hqdvd hqne
    have hmem : q ∈ spList2 := spList2_mem hq2 hq108
    have hcond := hall q hmem
    rw [decide_eq_true_iff] at hcond
    rcases hcond with hmod | heq
    · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hqdvd)
    · exact hqne heq.symm
  intro m hmlt hmdvd
  by_contra hm1
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hmdvd
    have hzero : n = 0 := Nat.eq_zero_of_zero_dvd hmdvd
    omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 from hm1)
  have hpdm : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
  have pdvd : p ∣ n := dvd_trans hpdvd hmdvd
  have plt : p < n := lt_of_le_of_lt hpdm hmlt
  have hp2 : 2 ≤ p := hpprime.two_le
  by_cases hp108 : p ≤ 108
  · exact key p hp2 hp108 pdvd (by omega)
  · have hp109 : 109 ≤ p := by omega
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' pdvd
    have hdiv2 : 2 ≤ n / p := by
      have hpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) pdvd) hpprime.pos
      by_contra hlt
      have h1 : n / p = 1 := by omega
      rw [h1, mul_one] at hmul
      omega
    have hdiv108 : n / p ≤ 108 := by
      have hle : 109 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right (n / p) hp109
      rw [hmul] at hle
      omega
    obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd (show n / p ≠ 1 by omega)
    have hq2 : 2 ≤ q := hqprime.two_le
    have hqle : q ≤ n / p := Nat.le_of_dvd (by omega) hqdvd
    have hq108 : q ≤ 108 := le_trans hqle hdiv108
    have hqdn : q ∣ n := by
      obtain ⟨k, hk⟩ := hqdvd
      exact ⟨p * k, by rw [← hmul, hk]; ring⟩
    have hqne : q ≠ n := by
      have hlt : n / p < n := Nat.div_lt_self (by omega) hpprime.one_lt
      omega
    exact key q hq2 hq108 hqdn hqne

theorem rfast2_iff (n : ℕ) : rfast2 n ↔ Nat.Prime n ∧ n ≠ 2 := by
  unfold rfast2
  by_cases hn : n ≤ 11789
  · constructor
    · rintro (⟨_, h, hne⟩ | ⟨hgt, _, _⟩)
      · exact ⟨prime_of_smallOK2 hn h, hne⟩
      · omega
    · rintro ⟨hp, hne⟩
      exact Or.inl ⟨hn, smallOK2_of_prime hp, hne⟩
  · constructor
    · rintro (⟨hle, _, _⟩ | ⟨_, hp, hne⟩)
      · omega
      · exact ⟨hp, hne⟩
    · rintro ⟨hp, hne⟩
      exact Or.inr ⟨by omega, hp, hne⟩

theorem goal_pred_inf2 : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  rw [hset]
  exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)

theorem rfast2_inf : (Set.ofPred rfast2).Infinite := by
  have hset : Set.ofPred rfast2 = Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) := by
    ext n
    simp only [Set.mem_ofPred_eq]
    exact rfast2_iff n
  rw [hset]
  exact goal_pred_inf2

theorem count_eq_fast2 (a : ℕ) :
    Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) a = Nat.count rfast2 a := by
  induction a with
  | zero => rfl
  | succ n ih =>
      rw [Nat.count_succ, Nat.count_succ, ih]
      by_cases h : rfast2 n
      · rw [if_pos h, if_pos ((rfast2_iff n).mp h)]
      · rw [if_neg h, if_neg (fun hh => h ((rfast2_iff n).mpr hh))]

theorem nth_eq_fast2 (k : ℕ) :
    Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) k = Nat.nth rfast2 k := by
  apply le_antisymm
  · have h1 : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)
        (Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) k) ≤ k :=
      (Nat.count_le_iff_le_nth goal_pred_inf2).mpr le_rfl
    rw [count_eq_fast2] at h1
    exact (Nat.count_le_iff_le_nth rfast2_inf).mp h1
  · have h1 : Nat.count rfast2 (Nat.nth rfast2 k) ≤ k :=
      (Nat.count_le_iff_le_nth rfast2_inf).mpr le_rfl
    rw [← count_eq_fast2] at h1
    exact (Nat.count_le_iff_le_nth goal_pred_inf2).mp h1

theorem sum_nth_eq_sum_filter (r : ℕ → Prop) [DecidablePred r] (f : ℕ → ℚ) (N : ℕ) :
    (∑ i ∈ Finset.range (Nat.count r N), f (Nat.nth r i))
      = ∑ x ∈ Finset.range N, (if r x then f x else 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Nat.count_succ]
      by_cases h : r N
      · rw [if_pos h, Finset.sum_range_succ, Nat.nth_count h, ih]
        rw [Finset.sum_range_succ, if_pos h]
      · rw [if_neg h, add_zero, ih]
        rw [Finset.sum_range_succ, if_neg h, add_zero]

def Tnat2 : ℕ :=
  ∑ x ∈ Finset.range 11789, if rfast2 x then (10^16 / x) else 0

theorem Tnat2_cert : (Tnat2 + 1411) * 981075 < 10^16 * 1962146 := by
  unfold Tnat2
  decide

theorem sum_inv_odd_prime_range_1411_lt :
    ∑ i ∈ Finset.range 1411,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 2 - 4 / 981075 := by
  have hconv : ∀ i : ℕ,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
        = ((Nat.nth rfast2 i : ℕ) : ℚ)⁻¹ := by
    intro i
    rw [nth_eq_fast2 i]
  have hsum : ∑ i ∈ Finset.range 1411,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      = ∑ i ∈ Finset.range 1411, ((Nat.nth rfast2 i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_congr rfl (fun i _ => hconv i)
  rw [hsum]
  have hc : Nat.count rfast2 11789 = 1411 := by decide
  rw [← hc]
  rw [sum_nth_eq_sum_filter rfast2 (fun x : ℕ => ((x : ℕ) : ℚ)⁻¹) 11789]
  have hterm : ∀ x ∈ Finset.range 11789,
      (if rfast2 x then ((x : ℕ) : ℚ)⁻¹ else 0)
        ≤ (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ) := by
    intro x hx
    by_cases h : rfast2 x
    · rw [if_pos h, if_pos h]
      obtain ⟨hpx, hxne⟩ := (rfast2_iff x).mp h
      have hxpos : 0 < x := hpx.pos
      have hnat : 10^16 ≤ x * (10^16 / x + 1) := by
        have hdm := Nat.div_add_mod (10^16) x
        have hmod := Nat.mod_lt (10^16) hxpos
        nlinarith
      have hDq : (0 : ℚ) < (10^16 : ℚ) := by norm_num
      have hnatq : (10^16 : ℚ) ≤ (x : ℚ) * (((10^16 / x : ℕ) : ℚ) + 1) := by
        exact_mod_cast hnat
      have hxinv : 0 ≤ ((x : ℕ) : ℚ)⁻¹ := by positivity
      rw [le_div_iff₀ hDq]
      calc ((x : ℕ) : ℚ)⁻¹ * (10^16 : ℚ)
          ≤ ((x : ℕ) : ℚ)⁻¹ * ((x : ℚ) * (((10^16 / x : ℕ) : ℚ) + 1)) := by
            apply mul_le_mul_of_nonneg_left hnatq hxinv
        _ = ((10^16 / x : ℕ) : ℚ) + 1 := by
            field_simp
    · rw [if_neg h]
      positivity
  have h1 : ∑ x ∈ Finset.range 11789, (if rfast2 x then ((x : ℕ) : ℚ)⁻¹ else 0)
      ≤ ∑ x ∈ Finset.range 11789,
          (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ) :=
    Finset.sum_le_sum hterm
  have h2 : ∑ x ∈ Finset.range 11789,
        (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ)
      = (∑ x ∈ Finset.range 11789,
          (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)) / (10^16 : ℚ) := by
    rw [Finset.sum_div]
  have h3 : ∑ x ∈ Finset.range 11789,
      (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)
      = (Tnat2 : ℚ) + 1411 := by
    have hsplit : ∑ x ∈ Finset.range 11789,
        (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)
        = (∑ x ∈ Finset.range 11789, (if rfast2 x then ((10^16 / x : ℕ) : ℚ) else 0))
          + ∑ x ∈ Finset.range 11789, (if rfast2 x then (1 : ℚ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : rfast2 x <;> simp [h]
    rw [hsplit]
    have hA : ∑ x ∈ Finset.range 11789, (if rfast2 x then ((10^16 / x : ℕ) : ℚ) else 0)
        = (Tnat2 : ℚ) := by
      rw [Tnat2, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : rfast2 x <;> simp [h]
    have hB : ∑ x ∈ Finset.range 11789, (if rfast2 x then (1 : ℚ) else 0) = 1411 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.filter rfast2 (Finset.range 11789)).card = 1411 := by
        rw [← Nat.count_eq_card_filter_range (p := rfast2) (n := 11789), hc]
      exact_mod_cast hcard
    rw [hA, hB]
  rw [h2, h3] at h1
  have hcertQ : (((Tnat2 : ℚ) + 1411) * 981075) < ((10^16 : ℚ) * 1962146) := by
    exact_mod_cast Tnat2_cert
  have hfinal : ((Tnat2 : ℚ) + 1411) / (10^16 : ℚ) < 2 - 4 / 981075 := by
    have hD : (0 : ℚ) < (10^16 : ℚ) := by norm_num
    have hEq : (2 : ℚ) - 4 / 981075 = 1962146 / 981075 := by norm_num
    rw [hEq, lt_div_iff₀ (by norm_num : (0 : ℚ) < 981075)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    nlinarith [hcertQ]
  exact lt_of_le_of_lt h1 hfinal
-- simp.AI include end: sum_inv_odd_prime_range_1411_lt

theorem giuga_branch_card_ge_1412 (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    1412 ≤ M.primeFactors.card := by
  by_contra hlt
  have hle : M.primeFactors.card ≤ 1411 := by omega
  have hgt : 1411 < M.primeFactors.card :=
    giuga_branch_card_gt_of_envelope M 1411 hM hsq hodd h hle
      sum_inv_odd_prime_range_1411_lt
  omega
-- simp.AI include end: giuga_branch_card_ge_1412

-- simp.AI include begin: giuga_branch_card_even sha256=aef757b4afd2316c3b9e33be9bb3cd58fde9de39a6741ad4b804fb318fd05d1c
private lemma sum_mod_two_map_aux (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ x ∈ s, f x % 2 = 1) :
    (∑ x ∈ s, f x) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : f a % 2 = 1 := h a (Finset.mem_insert_self a s)
      have hs : ∀ x ∈ s, f x % 2 = 1 := fun x hx => h x (Finset.mem_insert_of_mem hx)
      have h2 : (∑ x ∈ s, f x) % 2 = s.card % 2 := ih hs
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      omega

theorem giuga_branch_card_even (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    Even M.primeFactors.card := by
  have hterm : ∀ p ∈ M.primeFactors, (fun q : ℕ => M / q) p % 2 = 1 := by
    intro p hp
    rw [← Nat.odd_iff]
    exact Odd.of_dvd_nat hodd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
  have haux := sum_mod_two_map_aux M.primeFactors (fun q : ℕ => M / q) hterm
  have hrhs : (2 * M - 4) % 2 = 0 := by
    have h2 : 2 * M - 4 = 2 * (M - 2) := by omega
    rw [h2, Nat.mul_mod_right]
  rw [Nat.even_iff]
  have key := haux
  rw [h, hrhs] at key
  exact key.symm
-- simp.AI include end: giuga_branch_card_even

-- simp.AI include begin: giuga_branch_card1412_false sha256=25b2b8dd36f04436514e0b22e59ec7a379db015dbf2186830ef37475cac63a0b
-- dependencies follow

-- simp.AI include begin: giuga_branch_card1412_small_prime_mem_9100 sha256=195ceeea7d4521058eba3d8740f8af9179c8b4fac9913adcdd92eef1483525ad
-- giuga_branch_card1412_small_prime_mem_9100

-- simp.AI include begin: giuga_branch_card1412_small_prime_mem_8700 sha256=5cce58071b931f04cb00b82c3a7dc4c46c4c17168f2c893c0de7c475f6c4e684
-- giuga_branch_card1412_small_prime_mem_8700

-- simp.AI include begin: giuga_branch_recip_gt_ceiling sha256=be112c63ff7a1c517aa07ef795e36356b2b3a4d76906e46faf3ed458998f1cec
-- The reciprocal sum of a branch M lies strictly above 2 - 4/981075.

-- simp.AI include begin: giuga_branch_M_upper_of_recip_ceiling sha256=cbdc09882dba8c452cf7b9476c3ffb845fbc2d40dd9d4da3cd1a7e59a765799a
-- Upper bound bridge: any strict reciprocal ceiling S < 2 caps M by 4/(2-S).

-- simp.AI include begin: giuga_branch_recip_sum_bound sha256=078429da3265c8acec33a4af15055c114f1acf75a32ef89676000ec25fe18e95
theorem giuga_branch_M_lower_quadratic (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    981075 ≤ M := by
  have hk : 990 ≤ M.primeFactors.card := giuga_branch_card_ge_990 M hsq hM hodd h
  have hb : M.primeFactors.card * (M.primeFactors.card + 1) ≤ M + 15 :=
    giuga_profile_rank_bound M hodd hsq hM h
  have hk2 : 990 * 991 ≤ M.primeFactors.card * (M.primeFactors.card + 1) := by nlinarith [hk]
  nlinarith [hk2, hb]
-- simp.AI include end: giuga_branch_M_lower_quadratic
theorem giuga_branch_recip_gt_ceiling (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (2 : ℚ) - 4 / 981075 < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  by_contra hcon
  push_neg at hcon
  have hS2 : (2 : ℚ) - 4 / 981075 < 2 := by norm_num
  have hle := giuga_branch_M_upper_of_recip_ceiling M hM hsq h ((2 : ℚ) - 4 / 981075) hcon hS2
  have hle' : (M : ℚ) ≤ 981075 := by
    calc (M : ℚ) ≤ (4 : ℚ) / (2 - ((2 : ℚ) - 4 / 981075)) := hle
      _ = 981075 := by norm_num
  have hlow := giuga_branch_M_lower_quadratic M hsq hM hodd h
  have hlowq : (981075 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hlow
  have heqMq : (M : ℚ) = 981075 := by linarith
  have heqM : M = 981075 := by exact_mod_cast heqMq
  have hsq' : Squarefree 981075 := by rw [← heqM]; exact hsq
  have hunit : IsUnit (5 : ℕ) := hsq' 5 ⟨39243, by norm_num⟩
  have h5dvd : (5 : ℕ) ∣ 1 := isUnit_iff_dvd_one.mp hunit
  rcases h5dvd with ⟨k, hk⟩
  omega
-- simp.AI include end: giuga_branch_recip_gt_ceiling

-- simp.AI include begin: sum_inv_odd_prime_range_1411_lt_strong sha256=4378253bebc69aff1ff7fc1705906573d98647a06ec939859239d3fc31c6d242
-- sum_inv_odd_prime_range_1411_lt_strong

-- simp.AI include begin: sum_inv_odd_prime_range_1411_lt sha256=ad15c52117ae64badcfb4a732eef8d401af048459c680fccee5d60531f54ee83
theorem Tnat2_tight_cert : (Tnat2 + 1411) * 100000 < 10^16 * 199994 := by
  unfold Tnat2
  decide

theorem sum_inv_odd_prime_range_1411_lt_strong :
    ∑ i ∈ Finset.range 1411,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 199994 / 100000 := by
  have hconv : ∀ i : ℕ,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
        = ((Nat.nth rfast2 i : ℕ) : ℚ)⁻¹ := by
    intro i
    rw [nth_eq_fast2 i]
  have hsum : ∑ i ∈ Finset.range 1411,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      = ∑ i ∈ Finset.range 1411, ((Nat.nth rfast2 i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_congr rfl (fun i _ => hconv i)
  rw [hsum]
  have hc : Nat.count rfast2 11789 = 1411 := by decide
  rw [← hc]
  rw [sum_nth_eq_sum_filter rfast2 (fun x : ℕ => ((x : ℕ) : ℚ)⁻¹) 11789]
  have hterm : ∀ x ∈ Finset.range 11789,
      (if rfast2 x then ((x : ℕ) : ℚ)⁻¹ else 0)
        ≤ (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ) := by
    intro x hx
    by_cases h : rfast2 x
    · rw [if_pos h, if_pos h]
      obtain ⟨hpx, hxne⟩ := (rfast2_iff x).mp h
      have hxpos : 0 < x := hpx.pos
      have hnat : 10^16 ≤ x * (10^16 / x + 1) := by
        have hdm := Nat.div_add_mod (10^16) x
        have hmod := Nat.mod_lt (10^16) hxpos
        nlinarith
      have hDq : (0 : ℚ) < (10^16 : ℚ) := by norm_num
      have hnatq : (10^16 : ℚ) ≤ (x : ℚ) * (((10^16 / x : ℕ) : ℚ) + 1) := by
        exact_mod_cast hnat
      have hxinv : 0 ≤ ((x : ℕ) : ℚ)⁻¹ := by positivity
      rw [le_div_iff₀ hDq]
      calc ((x : ℕ) : ℚ)⁻¹ * (10^16 : ℚ)
          ≤ ((x : ℕ) : ℚ)⁻¹ * ((x : ℚ) * (((10^16 / x : ℕ) : ℚ) + 1)) := by
            apply mul_le_mul_of_nonneg_left hnatq hxinv
        _ = ((10^16 / x : ℕ) : ℚ) + 1 := by
            field_simp
    · rw [if_neg h]
      positivity
  have h1 : ∑ x ∈ Finset.range 11789, (if rfast2 x then ((x : ℕ) : ℚ)⁻¹ else 0)
      ≤ ∑ x ∈ Finset.range 11789,
          (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ) :=
    Finset.sum_le_sum hterm
  have h2 : ∑ x ∈ Finset.range 11789,
        (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ)
      = (∑ x ∈ Finset.range 11789,
          (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)) / (10^16 : ℚ) := by
    rw [Finset.sum_div]
  have h3 : ∑ x ∈ Finset.range 11789,
      (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)
      = (Tnat2 : ℚ) + 1411 := by
    have hsplit : ∑ x ∈ Finset.range 11789,
        (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)
        = (∑ x ∈ Finset.range 11789, (if rfast2 x then ((10^16 / x : ℕ) : ℚ) else 0))
          + ∑ x ∈ Finset.range 11789, (if rfast2 x then (1 : ℚ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : rfast2 x <;> simp [h]
    rw [hsplit]
    have hA : ∑ x ∈ Finset.range 11789, (if rfast2 x then ((10^16 / x : ℕ) : ℚ) else 0)
        = (Tnat2 : ℚ) := by
      rw [Tnat2, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : rfast2 x <;> simp [h]
    have hB : ∑ x ∈ Finset.range 11789, (if rfast2 x then (1 : ℚ) else 0) = 1411 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.filter rfast2 (Finset.range 11789)).card = 1411 := by
        rw [← Nat.count_eq_card_filter_range (p := rfast2) (n := 11789), hc]
      exact_mod_cast hcard
    rw [hA, hB]
  rw [h2, h3] at h1
  have hcertQ : (((Tnat2 : ℚ) + 1411) * 100000) < ((10^16 : ℚ) * 199994) := by
    exact_mod_cast Tnat2_tight_cert
  have hfinal : ((Tnat2 : ℚ) + 1411) / (10^16 : ℚ) < 199994 / 100000 := by
    have hD : (0 : ℚ) < (10^16 : ℚ) := by norm_num
    have hE : (0 : ℚ) < (100000 : ℚ) := by norm_num
    rw [div_lt_div_iff₀ hD hE]
    nlinarith [hcertQ]
  exact lt_of_le_of_lt h1 hfinal
-- simp.AI include end: sum_inv_odd_prime_range_1411_lt_strong

theorem giuga_branch_card1412_small_prime_mem_8700 (M q : ℕ)
    (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)
    (hcard : M.primeFactors.card = 1412)
    (hqprime : Nat.Prime q) (hqne : q ≠ 2) (hqle : q ≤ 8700) :
    q ∈ M.primeFactors := by
  by_contra hqnotmem
  have hactual : (2 : ℚ) - 4 / 981075 < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ :=
    giuga_branch_recip_gt_ceiling M hM hsq hodd h
  have h2not : (2 : ℕ) ∉ M.primeFactors := by
    intro h2mem
    have hdvd : 2 ∣ M := ((Nat.mem_primeFactors).mp h2mem).2.1
    obtain ⟨k, hk⟩ := hdvd
    obtain ⟨t, ht⟩ := hodd
    omega
  let T : Finset ℕ := insert q M.primeFactors
  have hTcard : T.card = 1413 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (by simpa using hqnotmem), hcard]
  have hTprime : ∀ p ∈ T, Nat.Prime p := by
    intro p hp
    dsimp [T] at hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hpM
    · exact hqprime
    · exact ((Nat.mem_primeFactors).mp hpM).1
  have hTnot2 : ∀ p ∈ T, p ≠ 2 := by
    intro p hp hp2
    dsimp [T] at hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hpM
    · exact hqne hp2
    · exact h2not (by simpa [hp2] using hpM)
  have henv := sum_inv_odd_prime_envelope 1413 T hTprime hTnot2 (le_of_eq hTcard)
  have hsplit : ∑ p ∈ T, (p : ℚ)⁻¹ = (q : ℚ)⁻¹ + ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
    dsimp [T]
    rw [Finset.sum_insert (by simpa using hqnotmem)]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have hc1411 : Nat.count rfast2 11789 = 1411 := by decide
  have hc_pred1411 : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11789 = 1411 := by
    rw [count_eq_fast2, hc1411]
  have hle1411 : 11789 ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1411 := by
    have hcountle : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11789 ≤ 1411 := by
      rw [hc_pred1411]
    exact (Nat.count_le_iff_le_nth hinf).mp hcountle
  have hc1412 : Nat.count rfast2 11801 = 1412 := by decide
  have hc_pred1412 : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11801 = 1412 := by
    rw [count_eq_fast2, hc1412]
  have hle1412 : 11801 ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1412 := by
    have hcountle : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11801 ≤ 1412 := by
      rw [hc_pred1412]
    exact (Nat.count_le_iff_le_nth hinf).mp hcountle
  have hinv1411 :
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1411 : ℕ) : ℚ)⁻¹ ≤ (11789 : ℚ)⁻¹ := by
    have hpos : (0 : ℚ) < (11789 : ℚ) := by norm_num
    have hle : (11789 : ℚ) ≤
        (Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1411 : ℕ) := by exact_mod_cast hle1411
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hpos hle
  have hinv1412 :
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1412 : ℕ) : ℚ)⁻¹ ≤ (11801 : ℚ)⁻¹ := by
    have hpos : (0 : ℚ) < (11801 : ℚ) := by norm_num
    have hle : (11801 : ℚ) ≤
        (Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1412 : ℕ) := by exact_mod_cast hle1412
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hpos hle
  have hSstrong := sum_inv_odd_prime_range_1411_lt_strong
  have hHle : (∑ i ∈ Finset.range 1413,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹)
      ≤ (199994 / 100000 : ℚ) + (11789 : ℚ)⁻¹ + (11801 : ℚ)⁻¹ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    change (∑ i ∈ Finset.range 1411,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹)
      + ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1411 : ℕ) : ℚ)⁻¹
      + ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1412 : ℕ) : ℚ)⁻¹ ≤ _
    linarith [hinv1411, hinv1412, hSstrong]
  have hsumM : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      ≤ (199994 / 100000 : ℚ) + (11789 : ℚ)⁻¹ + (11801 : ℚ)⁻¹ - (q : ℚ)⁻¹ := by
    have h1 : (q : ℚ)⁻¹ + ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ ≤
        ∑ i ∈ Finset.range 1413,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := by
      rw [← hsplit]
      exact henv
    linarith [hHle, h1]
  have hqinv : (1 : ℚ) / 8700 ≤ (q : ℚ)⁻¹ := by
    have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hqprime.pos
    have hdenpos : (0 : ℚ) < 8700 := by norm_num
    rw [← one_div]
    rw [div_le_div_iff₀ hdenpos hqpos]
    have hleQ : (q : ℚ) ≤ 8700 := by exact_mod_cast hqle
    simpa using hleQ
  have hR : (199994 / 100000 : ℚ) + (11789 : ℚ)⁻¹ + (11801 : ℚ)⁻¹
      - (2 - 4 / 981075) < (1 : ℚ) / 8700 := by
    norm_num
  have hbound1 : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      ≤ (199994 / 100000 : ℚ) + (11789 : ℚ)⁻¹ + (11801 : ℚ)⁻¹ - (1 : ℚ) / 8700 := by
    linarith [hsumM, hqinv]
  linarith [hactual, hbound1, hR]
-- simp.AI include end: giuga_branch_card1412_small_prime_mem_8700

-- simp.AI include begin: giuga_branch_M_ge_three_pow1412 sha256=3dd8d860e81ff2b10611f92b0426c5d58cd44182df51ef1ed513ae426e291e28
-- goal created

-- simp.AI include begin: giuga_branch_least_prime_power_1412 sha256=2aed9fd9487a24143c91598442b5b981aefbe90345129fb9f8e36b0f7a8d2410
-- goal created

-- simp.AI include begin: giuga_branch_least_prime_cofactor_ge_pow1411 sha256=dc138515ad521cc87e4411077e3a885993be104e87ba893654aa67251056f59b
-- Least-prime cofactor power floor: with >=1411 prime factors all > p, M/p >= p^1411.

-- simp.AI include begin: giuga_branch_cofactor_card_ge_1411 sha256=81f79f09e97844aa3b754d14173914211d6b640794ed01aa52eaca7520d4af1c
-- simp.AI include begin: giuga_branch_card_ge_1412 sha256=e383bdc8b43bb473e69df190e01aeec9126e3b67ba560e8ae283342ca8482b34
-- simp.AI include begin: giuga_branch_card_gt_of_envelope sha256=08c765bc85341506835033502cdedd53d0880d52435b7f024680ed9a3701ff72
-- giuga_branch_card_gt_of_envelope: envelope squeeze corollary

-- simp.AI include begin: giuga_branch_rank_envelope sha256=bb072c9443e5eb9ac1a791a4cc4043a128d0b96f031a7ec2788777421276d62d
-- Numeric kill criterion: card*(card+1) <= 15 + 4/(2 - S_K) for any envelope S_K < 2.

-- simp.AI include begin: giuga_branch_M_upper_of_recip_ceiling sha256=cbdc09882dba8c452cf7b9476c3ffb845fbc2d40dd9d4da3cd1a7e59a765799a
-- Upper bound bridge: any strict reciprocal ceiling S < 2 caps M by 4/(2-S).

-- simp.AI include begin: giuga_branch_recip_sum_bound sha256=078429da3265c8acec33a4af15055c114f1acf75a32ef89676000ec25fe18e95
theorem giuga_branch_cofactor_card_ge_1411 (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hr : r ∈ M.primeFactors) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    1411 ≤ (M / r).primeFactors.card := by
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hdiv : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hAeq : M = r * (M / r) := (Nat.mul_div_cancel' hdiv).symm
  have hcop : Nat.Coprime r (M / r) := by
    rw [hrprime.coprime_iff_not_dvd]
    intro hd
    have h2 : r * r ∣ M := by
      rw [hAeq]
      exact Nat.mul_dvd_mul_left r hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq r) hrprime h2
  have hr0 : M / r ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hAeq
    omega
  have hpf : M.primeFactors = {r} ∪ (M / r).primeFactors := by
    conv_lhs => rw [hAeq]
    rw [Nat.primeFactors_mul hrprime.ne_zero hr0]
    rw [hrprime.primeFactors]
  have hdisj : Disjoint ({r} : Finset ℕ) (M / r).primeFactors := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact (hrprime.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hmem)
  have hcardM : M.primeFactors.card = (M / r).primeFactors.card + 1 := by
    rw [hpf, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  have h1412 : 1412 ≤ M.primeFactors.card :=
    giuga_branch_card_ge_1412 M hsq hM hodd h
  omega
-- simp.AI include end: giuga_branch_cofactor_card_ge_1411

-- simp.AI include begin: pow_card_le_prod_aux sha256=65b525561560a5caba025fe17b72b28672e50b477b3f778659ea15989b528048
theorem pow_card_le_prod_aux (s : Finset ℕ) (a : ℕ) (hs : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, pow_succ']
      have hxle : a ≤ x := hs x (Finset.mem_insert_self x s)
      have hs' : ∀ y ∈ s, a ≤ y := fun y hy => hs y (Finset.mem_insert_of_mem hy)
      calc a * a ^ s.card ≤ x * ∏ y ∈ s, y := Nat.mul_le_mul hxle (ih hs')
-- simp.AI include end: pow_card_le_prod_aux

theorem giuga_branch_least_prime_cofactor_ge_pow1411 (M p : ℕ)
    (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hp : p ∈ M.primeFactors) (hpmin : ∀ q ∈ M.primeFactors, p ≤ q)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    p ^ 1411 ≤ M / p := by
  have hpprime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hcard : 1411 ≤ (M / p).primeFactors.card :=
    giuga_branch_cofactor_card_ge_1411 M p hM hsq hodd hp h
  have hsqdiv : Squarefree (M / p) := by
    intro x hx
    exact hsq x (dvd_trans hx (Nat.div_dvd_of_dvd hpdvd))
  have hM0 : M ≠ 0 := by omega
  have hge : ∀ q ∈ (M / p).primeFactors, p ≤ q := by
    intro q hq
    have hqprime : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
    have hqdvd : q ∣ M / p := (Nat.mem_primeFactors.mp hq).2.1
    have hqdvdM : q ∣ M := dvd_trans hqdvd (Nat.div_dvd_of_dvd hpdvd)
    have hqM : q ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hqprime, hqdvdM, hM0⟩
    exact hpmin q hqM
  have hprod : p ^ (M / p).primeFactors.card ≤ ∏ q ∈ (M / p).primeFactors, q :=
    pow_card_le_prod_aux (M / p).primeFactors p hge
  have heq : (M / p) = ∏ q ∈ (M / p).primeFactors, q :=
    prod_primeFactors_squarefree (M / p) hsqdiv
  have hp2 : 2 ≤ p := hpprime.two_le
  calc p ^ 1411 ≤ p ^ (M / p).primeFactors.card :=
        Nat.pow_le_pow_right (by omega : 1 ≤ p) hcard
    _ ≤ ∏ q ∈ (M / p).primeFactors, q := hprod
    _ = M / p := heq.symm
-- simp.AI include end: giuga_branch_least_prime_cofactor_ge_pow1411

theorem giuga_branch_least_prime_power_1412 (M p : ℕ)
    (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hp : p ∈ M.primeFactors) (hpmin : ∀ q ∈ M.primeFactors, p ≤ q)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    p ^ 1412 ≤ M := by
  have h1 := giuga_branch_least_prime_cofactor_ge_pow1411 M p hM hsq hodd hp hpmin h
  have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  calc
    p ^ 1412 = p ^ 1411 * p := by
      rw [show 1412 = 1411 + 1 by norm_num, pow_succ]
    _ ≤ (M / p) * p := Nat.mul_le_mul_right p h1
    _ = M := Nat.div_mul_cancel hdvd
-- simp.AI include end: giuga_branch_least_prime_power_1412

theorem giuga_branch_M_ge_three_pow1412 (M p : ℕ)
    (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hp : p ∈ M.primeFactors) (hpmin : ∀ q ∈ M.primeFactors, p ≤ q)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    3 ^ 1412 ≤ M := by
  have hpow := giuga_branch_least_prime_power_1412 M p hM hsq hodd hp hpmin h
  have hp3 : 3 ≤ p := by
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      subst p
      have h2dvd : 2 ∣ M := Nat.dvd_of_mem_primeFactors hp
      rcases hodd with ⟨k, hk⟩
      rcases h2dvd with ⟨t, ht⟩
      omega
    have h2le : 2 ≤ p := hp_prime.two_le
    omega
  have h3p : 3 ^ 1412 ≤ p ^ 1412 := by
    gcongr
  exact le_trans h3p hpow
-- simp.AI include end: giuga_branch_M_ge_three_pow1412

theorem giuga_branch_card1412_small_prime_mem_9100 (M q : ℕ)
    (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)
    (hcard : M.primeFactors.card = 1412)
    (hqprime : Nat.Prime q) (hqne : q ≠ 2) (hqle : q ≤ 9100) :
    q ∈ M.primeFactors := by
  by_contra hqnotmem
  have h2not : (2 : ℕ) ∉ M.primeFactors := by
    intro h2mem
    have hdvd : 2 ∣ M := ((Nat.mem_primeFactors).mp h2mem).2.1
    obtain ⟨k, hk⟩ := hdvd
    obtain ⟨t, ht⟩ := hodd
    omega
  have h3mem : 3 ∈ M.primeFactors :=
    giuga_branch_card1412_small_prime_mem_8700 M 3 hM hodd hsq h hcard
      (by norm_num) (by norm_num) (by norm_num)
  have hpmin : ∀ r ∈ M.primeFactors, 3 ≤ r := by
    intro r hr
    have hrprime := ((Nat.mem_primeFactors).mp hr).1
    have hrne2 : r ≠ 2 := by
      intro h2
      apply h2not
      rwa [← h2]
    have hr2 : 2 ≤ r := hrprime.two_le
    omega
  have hpow : 3 ^ 1412 ≤ M :=
    giuga_branch_M_ge_three_pow1412 M 3 hM hsq hodd h3mem hpmin h
  have hbase : (1000000000 : ℕ) ≤ 3 ^ 20 := by norm_num
  have hmono : 3 ^ 20 ≤ 3 ^ 1412 :=
    pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) (by norm_num : 20 ≤ 1412)
  have hMge : (1000000000 : ℕ) ≤ M := le_trans (le_trans hbase hmono) hpow
  have hMq : (1000000000 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hMge
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have hpos : 0 < M := by omega
    exact_mod_cast hpos
  have hdiv : (4 : ℚ) / (M : ℚ) ≤ (4 : ℚ) / 1000000000 := by
    rw [div_le_div_iff₀ hMpos (by norm_num)]
    nlinarith [hMq]
  have heqsum : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = (2 : ℚ) - 4 / (M : ℚ) :=
    giuga_branch_recip_sum_bound M hM hsq h
  have hactual : (2 : ℚ) - 4 / 1000000000 ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
    rw [heqsum]
    linarith [hdiv]
  let T : Finset ℕ := insert q M.primeFactors
  have hTcard : T.card = 1413 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (by simpa using hqnotmem), hcard]
  have hTprime : ∀ p ∈ T, Nat.Prime p := by
    intro p hp
    dsimp [T] at hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hpM
    · exact hqprime
    · exact ((Nat.mem_primeFactors).mp hpM).1
  have hTnot2 : ∀ p ∈ T, p ≠ 2 := by
    intro p hp hp2
    dsimp [T] at hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hpM
    · exact hqne hp2
    · exact h2not (by simpa [hp2] using hpM)
  have henv := sum_inv_odd_prime_envelope 1413 T hTprime hTnot2 (le_of_eq hTcard)
  have hsplit : ∑ p ∈ T, (p : ℚ)⁻¹ = (q : ℚ)⁻¹ + ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
    dsimp [T]
    rw [Finset.sum_insert (by simpa using hqnotmem)]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have hc1411 : Nat.count rfast2 11789 = 1411 := by decide
  have hc_pred1411 : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11789 = 1411 := by
    rw [count_eq_fast2, hc1411]
  have hle1411 : 11789 ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1411 := by
    have hcountle : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11789 ≤ 1411 := by
      rw [hc_pred1411]
    exact (Nat.count_le_iff_le_nth hinf).mp hcountle
  have hc1412 : Nat.count rfast2 11801 = 1412 := by decide
  have hc_pred1412 : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11801 = 1412 := by
    rw [count_eq_fast2, hc1412]
  have hle1412 : 11801 ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1412 := by
    have hcountle : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11801 ≤ 1412 := by
      rw [hc_pred1412]
    exact (Nat.count_le_iff_le_nth hinf).mp hcountle
  have hinv1411 :
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1411 : ℕ) : ℚ)⁻¹ ≤ (11789 : ℚ)⁻¹ := by
    have hpos : (0 : ℚ) < (11789 : ℚ) := by norm_num
    have hle : (11789 : ℚ) ≤
        (Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1411 : ℕ) := by exact_mod_cast hle1411
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hpos hle
  have hinv1412 :
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1412 : ℕ) : ℚ)⁻¹ ≤ (11801 : ℚ)⁻¹ := by
    have hpos : (0 : ℚ) < (11801 : ℚ) := by norm_num
    have hle : (11801 : ℚ) ≤
        (Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1412 : ℕ) := by exact_mod_cast hle1412
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hpos hle
  have hSstrong := sum_inv_odd_prime_range_1411_lt_strong
  have hHle : (∑ i ∈ Finset.range 1413,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹)
      ≤ (199994 / 100000 : ℚ) + (11789 : ℚ)⁻¹ + (11801 : ℚ)⁻¹ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    change (∑ i ∈ Finset.range 1411,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹)
      + ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1411 : ℕ) : ℚ)⁻¹
      + ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1412 : ℕ) : ℚ)⁻¹ ≤ _
    linarith [hinv1411, hinv1412, hSstrong]
  have hsumM : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      ≤ (199994 / 100000 : ℚ) + (11789 : ℚ)⁻¹ + (11801 : ℚ)⁻¹ - (q : ℚ)⁻¹ := by
    have h1 : (q : ℚ)⁻¹ + ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ ≤
        ∑ i ∈ Finset.range 1413,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := by
      rw [← hsplit]
      exact henv
    linarith [hHle, h1]
  have hqinv : (1 : ℚ) / 9100 ≤ (q : ℚ)⁻¹ := by
    have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hqprime.pos
    have hdenpos : (0 : ℚ) < 9100 := by norm_num
    rw [← one_div]
    rw [div_le_div_iff₀ hdenpos hqpos]
    have hleQ : (q : ℚ) ≤ 9100 := by exact_mod_cast hqle
    simpa using hleQ
  have hR : (199994 / 100000 : ℚ) + (11789 : ℚ)⁻¹ + (11801 : ℚ)⁻¹
      - (2 - 4 / 1000000000) < (1 : ℚ) / 9100 := by
    norm_num
  have hbound1 : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      ≤ (199994 / 100000 : ℚ) + (11789 : ℚ)⁻¹ + (11801 : ℚ)⁻¹ - (1 : ℚ) / 9100 := by
    linarith [hsumM, hqinv]
  linarith [hactual, hbound1, hR]
-- simp.AI include end: giuga_branch_card1412_small_prime_mem_9100

-- simp.AI include begin: giuga_branch_card1412_prime_le_15594 sha256=19303e644ebb71cd5c4b778ff4e1ee649494bda4f317c8110bb0e7e413617c64
-- giuga_branch_card1412_prime_le_15594

-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
theorem Tnat2_sharp_cert : Tnat2 + 1411 < 199993587 * 100000000 := by
  unfold Tnat2
  decide

theorem sum_inv_odd_prime_range_1411_lt_199993587 :
    ∑ i ∈ Finset.range 1411,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 199993587 / 100000000 := by
  have hconv : ∀ i : ℕ,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
        = ((Nat.nth rfast2 i : ℕ) : ℚ)⁻¹ := by
    intro i
    rw [nth_eq_fast2 i]
  have hsum : ∑ i ∈ Finset.range 1411,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      = ∑ i ∈ Finset.range 1411, ((Nat.nth rfast2 i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_congr rfl (fun i _ => hconv i)
  rw [hsum]
  have hc : Nat.count rfast2 11789 = 1411 := by decide
  rw [← hc]
  rw [sum_nth_eq_sum_filter rfast2 (fun x : ℕ => ((x : ℕ) : ℚ)⁻¹) 11789]
  have hterm : ∀ x ∈ Finset.range 11789,
      (if rfast2 x then ((x : ℕ) : ℚ)⁻¹ else 0)
        ≤ (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ) := by
    intro x hx
    by_cases h : rfast2 x
    · rw [if_pos h, if_pos h]
      obtain ⟨hpx, hxne⟩ := (rfast2_iff x).mp h
      have hxpos : 0 < x := hpx.pos
      have hnat : 10^16 ≤ x * (10^16 / x + 1) := by
        have hdm := Nat.div_add_mod (10^16) x
        have hmod := Nat.mod_lt (10^16) hxpos
        nlinarith
      have hDq : (0 : ℚ) < (10^16 : ℚ) := by norm_num
      have hnatq : (10^16 : ℚ) ≤ (x : ℚ) * (((10^16 / x : ℕ) : ℚ) + 1) := by
        exact_mod_cast hnat
      have hxinv : 0 ≤ ((x : ℕ) : ℚ)⁻¹ := by positivity
      rw [le_div_iff₀ hDq]
      calc ((x : ℕ) : ℚ)⁻¹ * (10^16 : ℚ)
          ≤ ((x : ℕ) : ℚ)⁻¹ * ((x : ℚ) * (((10^16 / x : ℕ) : ℚ) + 1)) := by
            apply mul_le_mul_of_nonneg_left hnatq hxinv
        _ = ((10^16 / x : ℕ) : ℚ) + 1 := by
            field_simp
    · rw [if_neg h]
      positivity
  have h1 : ∑ x ∈ Finset.range 11789, (if rfast2 x then ((x : ℕ) : ℚ)⁻¹ else 0)
      ≤ ∑ x ∈ Finset.range 11789,
          (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ) :=
    Finset.sum_le_sum hterm
  have h2 : ∑ x ∈ Finset.range 11789,
        (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ)
      = (∑ x ∈ Finset.range 11789,
          (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)) / (10^16 : ℚ) := by
    rw [Finset.sum_div]
  have h3 : ∑ x ∈ Finset.range 11789,
      (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)
      = (Tnat2 : ℚ) + 1411 := by
    have hsplit : ∑ x ∈ Finset.range 11789,
        (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)
        = (∑ x ∈ Finset.range 11789, (if rfast2 x then ((10^16 / x : ℕ) : ℚ) else 0))
          + ∑ x ∈ Finset.range 11789, (if rfast2 x then (1 : ℚ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : rfast2 x <;> simp [h]
    rw [hsplit]
    have hA : ∑ x ∈ Finset.range 11789, (if rfast2 x then ((10^16 / x : ℕ) : ℚ) else 0)
        = (Tnat2 : ℚ) := by
      rw [Tnat2, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : rfast2 x <;> simp [h]
    have hB : ∑ x ∈ Finset.range 11789, (if rfast2 x then (1 : ℚ) else 0) = 1411 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.filter rfast2 (Finset.range 11789)).card = 1411 := by
        rw [← Nat.count_eq_card_filter_range (p := rfast2) (n := 11789), hc]
      exact_mod_cast hcard
    rw [hA, hB]
  rw [h2, h3] at h1
  have hcertQ : ((Tnat2 : ℚ) + 1411) < ((199993587 : ℚ) * 100000000) := by
    exact_mod_cast Tnat2_sharp_cert
  have hfinal : ((Tnat2 : ℚ) + 1411) / (10^16 : ℚ)
      < 199993587 / 100000000 := by
    have hD : (0 : ℚ) < (10^16 : ℚ) := by norm_num
    rw [div_lt_iff₀ hD]
    calc ((Tnat2 : ℚ) + 1411)
        < (199993587 : ℚ) * 100000000 := hcertQ
      _ = (199993587 / 100000000 : ℚ) * (10^16 : ℚ) := by
        norm_num
  exact lt_of_le_of_lt h1 hfinal
-- simp.AI include end: sum_inv_odd_prime_range_1411_lt_199993587

-- simp.AI include begin: giuga_branch_recip_sum_bound sha256=078429da3265c8acec33a4af15055c114f1acf75a32ef89676000ec25fe18e95
theorem sum_div_mod_prime_of_mem_primeFactors (M p : ℕ) (hM : Squarefree M)
    (hp : p ∈ M.primeFactors) :
    (∑ q ∈ M.primeFactors, M / q) % p = (M / p) % p := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add M.primeFactors (fun q => M / q) hp
  have hdvd : p ∣ ∑ q ∈ M.primeFactors.erase p, M / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (M / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hp_prime.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  have hsum_eq : (∑ q ∈ M.primeFactors, M / q) = M / p + p * k := by
    rw [← hsplit, hk, add_comm]
  rw [hsum_eq]
  exact Nat.add_mul_mod_self_left (M / p) p k
-- simp.AI include end: sum_div_mod_prime_of_mem_primeFactors
theorem dvd_div_add_four_of_deriv_eq_two_mul_sub_four (M p : ℕ)
    (hsq : Squarefree M) (hp : p ∈ M.primeFactors) (hM2 : 2 ≤ M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : p ∣ M / p + 4 := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hpp.two_le
  have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have h4 : 4 ≤ 2 * M := by omega
  have h1 : (2 * M - 4) % p = (M / p) % p := by
    rw [← h]
    exact sum_div_mod_prime_of_mem_primeFactors M p hsq hp
  have h2M : (2 * M) % p = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hdvd 2)
  have h3 : (2 * M - 4 + 4) % p = 0 := by
    rw [Nat.sub_add_cancel h4]; exact h2M
  have step : (M / p + 4) % p = ((2 * M - 4) + 4) % p := by
    rw [Nat.add_mod (M / p) 4 p, Nat.add_mod (2 * M - 4) 4 p, h1]
  have hfin : (M / p + 4) % p = 0 := step.trans h3
  exact Nat.dvd_of_mod_eq_zero hfin
-- simp.AI include end: dvd_div_add_four_of_deriv_eq_two_mul_sub_four

-- simp.AI include begin: giuga_branch_defect_value_injective sha256=e1776b4eb18ff326b78ec22ff8127705d8ec226dfa51fcc22942336b1a7bff1c
-- simp.AI include begin: giuga_prime_dvd_cofactor_add_four sha256=132ba86bff4cebf54a85569c5ce730c58ee5344b09b1d443e92a150a4fbf10b9
-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
theorem giuga_branch_defect_value_injective (M p q : ℕ)
    (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) (hq : q ∈ M.primeFactors)
    (heq : (M / p + 4) / p = (M / q + 4) / q) :
    p = q := by
  by_contra hne
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq
  have hdivp : p ∣ (M / p + 4) := by
    exact (giuga_prime_dvd_cofactor_add_four M hsq hM hderiv) p hp
  have hdivq : q ∣ (M / q + 4) := by
    exact (giuga_prime_dvd_cofactor_add_four M hsq hM hderiv) q hq
  let tp : ℕ := (M / p + 4) / p
  let tq : ℕ := (M / q + 4) / q
  have htpeq : tp = tq := by
    simpa [tp, tq] using heq
  have htp : p * tp = M / p + 4 := by
    have h := Nat.div_mul_cancel hdivp
    rw [Nat.mul_comm]
    simpa [tp] using h
  have htq : q * tq = M / q + 4 := by
    have h := Nat.div_mul_cancel hdivq
    rw [Nat.mul_comm]
    simpa [tq] using h
  have hmulp : p * (M / p) = M := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel hpM
  have hmulq : q * (M / q) = M := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel hqM
  have hpform : M + 4 * p = p ^ 2 * tp := by
    calc
      M + 4 * p = p * (M / p) + 4 * p := by rw [hmulp]
      _ = p * (M / p + 4) := by ring
      _ = p * (p * tp) := by rw [htp]
      _ = p ^ 2 * tp := by ring
  have hqform : M + 4 * q = q ^ 2 * tq := by
    calc
      M + 4 * q = q * (M / q) + 4 * q := by rw [hmulq]
      _ = q * (M / q + 4) := by ring
      _ = q * (q * tq) := by rw [htq]
      _ = q ^ 2 * tq := by ring
  have hpformZ : (M : ℤ) + 4 * (p : ℤ) = (p : ℤ) ^ 2 * (tp : ℤ) := by
    exact_mod_cast hpform
  have htpeqZ : (tp : ℤ) = (tq : ℤ) := by
    exact_mod_cast htpeq
  have hqformZ_tq : (M : ℤ) + 4 * (q : ℤ) = (q : ℤ) ^ 2 * (tq : ℤ) := by
    exact_mod_cast hqform
  have hqformZ : (M : ℤ) + 4 * (q : ℤ) = (q : ℤ) ^ 2 * (tp : ℤ) := by
    rw [htpeqZ]
    exact hqformZ_tq
  have hsubZ : ((p : ℤ) ^ 2 - (q : ℤ) ^ 2) * (tp : ℤ)
      = 4 * ((p : ℤ) - (q : ℤ)) := by
    nlinarith [hpformZ, hqformZ]
  have hfac : ((p : ℤ) - (q : ℤ))
      * (((p : ℤ) + (q : ℤ)) * (tp : ℤ) - 4) = 0 := by
    have hsquare : (p : ℤ) ^ 2 - (q : ℤ) ^ 2
        = ((p : ℤ) - (q : ℤ)) * ((p : ℤ) + (q : ℤ)) := by ring
    nlinarith [hsubZ, hsquare]
  have hneZ : (p : ℤ) - (q : ℤ) ≠ 0 := by
    intro hz
    have hpqZ : (p : ℤ) = (q : ℤ) := by linarith
    apply hne
    exact_mod_cast hpqZ
  have hsecond : ((p : ℤ) + (q : ℤ)) * (tp : ℤ) - 4 = 0 := by
    rcases mul_eq_zero.mp hfac with hz | hz
    · exact False.elim (hneZ hz)
    · exact hz
  have hsum : ((p : ℤ) + (q : ℤ)) * (tp : ℤ) = 4 := by linarith
  have hp2Z : (2 : ℤ) ≤ (p : ℤ) := by
    exact_mod_cast hpprime.two_le
  have hq2Z : (2 : ℤ) ≤ (q : ℤ) := by
    exact_mod_cast hqprime.two_le
  have hnePQZ : (p : ℤ) ≠ (q : ℤ) := by
    exact_mod_cast hne
  have hsumge : (5 : ℤ) ≤ (p : ℤ) + (q : ℤ) := by omega
  have htpgeNat : 1 ≤ tp := by
    by_contra h0
    have hlt : tp < 1 := Nat.lt_of_not_ge h0
    have hz : tp = 0 := Nat.lt_one_iff.mp hlt
    rw [hz, Nat.mul_zero] at htp
    have hpos : 0 < M / p + 4 := by positivity
    exact (Nat.ne_of_gt hpos) htp.symm
  have htpge : (1 : ℤ) ≤ (tp : ℤ) := by
    exact_mod_cast htpgeNat
  nlinarith [hsum, hsumge, htpge]
-- simp.AI include end: giuga_branch_defect_value_injective

theorem giuga_profile_sum_lower_bound (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4) :
    (M.primeFactors.card * (M.primeFactors.card + 1)) / 2 ≤
      ∑ p ∈ M.primeFactors, (M / p + 4) / p := by
  have comb : ∀ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x) →
      S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
    intro S
    induction S using Finset.induction_on_max with
    | empty => intro _; simp
    | insert a s hlt ih =>
      intro hS
      have hs : ∀ x ∈ s, 1 ≤ x := fun x hx => hS x (Finset.mem_insert_of_mem hx)
      have ha : 1 ≤ a := hS a (Finset.mem_insert_self a s)
      have hnotmem : a ∉ s := fun h => absurd (hlt a h) (lt_irrefl a)
      have hcard : s.card + 1 ≤ a := by
        have h0 : (0:ℕ) ∈ Finset.range a := Finset.mem_range.mpr (by omega)
        have hsub : s ⊆ (Finset.range a).erase 0 := by
          intro x hx
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (hlt x hx)⟩
          have := hs x hx
          omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem h0, Finset.card_range] at hc
        omega
      have ihm := ih hs
      rw [Finset.card_insert_of_notMem hnotmem, Finset.sum_insert hnotmem]
      have hstep : (s.card + 1) * (s.card + 1 + 1) =
          s.card * (s.card + 1) + 2 * (s.card + 1) := by ring
      rw [hstep]
      omega
  have hinj : Set.InjOn (fun p : ℕ => (M / p + 4) / p) (↑M.primeFactors : Set ℕ) := by
    intro p hp q hq heq
    exact giuga_branch_defect_value_injective M p q hsq hM hderiv hp hq heq
  have hcard : (M.primeFactors.image (fun p : ℕ => (M / p + 4) / p)).card
      = M.primeFactors.card := Finset.card_image_of_injOn hinj
  have hne : ∀ x ∈ M.primeFactors.image (fun p : ℕ => (M / p + 4) / p), 1 ≤ x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ M / p + 4 :=
      dvd_div_add_four_of_deriv_eq_two_mul_sub_four M p hsq hp hM hderiv
    have hpos : 0 < M / p + 4 := by
      have hz := Nat.zero_le (M / p)
      omega
    have hle : p ≤ M / p + 4 := Nat.le_of_dvd hpos hdvd
    exact (Nat.le_div_iff_mul_le hpprime.pos).mpr (by omega)
  have hsumid : ∑ x ∈ M.primeFactors.image (fun p : ℕ => (M / p + 4) / p), x
      = ∑ p ∈ M.primeFactors, (M / p + 4) / p := by
    simpa using Finset.sum_image (f := id) hinj
  have key := comb _ hne
  rw [hcard, hsumid] at key
  have h2 : M.primeFactors.card * (M.primeFactors.card + 1) ≤
      (∑ p ∈ M.primeFactors, (M / p + 4) / p) * 2 := by
    simpa [Nat.mul_comm] using key
  exact (Nat.div_le_iff_le_mul (k := 2) (by norm_num)).mpr (by omega)
-- simp.AI include end: giuga_profile_sum_lower_bound

-- simp.AI include begin: giuga_profile_sum_upper_bound sha256=6e5dde7b905478892ec2a34d1d9b0e0d03dbbc12718c365464dea0f03c7ad50c
-- simp.AI include begin: dvd_div_add_four_of_deriv_eq_two_mul_sub_four sha256=185f53dfa856e36891b512ad466b9732eb00a9e9f0d6178feb9a6fdc0146d5b4
-- assembly: include the congruence lemma first

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
theorem giuga_profile_sum_upper_bound (M : ℕ) (hodd : Odd M) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4) :
    3 * ∑ p ∈ M.primeFactors, (M / p + 4) / p ≤ 2 * M - 4 + 4 * M.primeFactors.card := by
  have step : ∀ p ∈ M.primeFactors, 3 * ((M / p + 4) / p) ≤ M / p + 4 := by
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ M / p + 4 :=
      dvd_div_add_four_of_deriv_eq_two_mul_sub_four M p hsq hp hM hderiv
    have h2 : p ≠ 2 := by
      intro h
      subst h
      exact Odd.not_two_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
    have hpos : 0 < M / p + 4 := by
      have hz := Nat.zero_le (M / p)
      omega
    have htpos : 0 < (M / p + 4) / p := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hpprime.pos
    have hmul : p * ((M / p + 4) / p) = M / p + 4 := Nat.mul_div_cancel' hdvd
    have hp3 : 3 ≤ p := by
      have := hpprime.two_le
      omega
    have h3 : 3 * ((M / p + 4) / p) ≤ p * ((M / p + 4) / p) :=
      Nat.mul_le_mul_right ((M / p + 4) / p) hp3
    rw [hmul] at h3
    exact h3
  have hsum : 3 * ∑ p ∈ M.primeFactors, (M / p + 4) / p
      = ∑ p ∈ M.primeFactors, 3 * ((M / p + 4) / p) := Finset.mul_sum _ _ _
  rw [hsum]
  have hle : ∑ p ∈ M.primeFactors, 3 * ((M / p + 4) / p)
      ≤ ∑ p ∈ M.primeFactors, (M / p + 4) := Finset.sum_le_sum step
  refine le_trans hle ?_
  rw [Finset.sum_add_distrib, hderiv]
  have hc : ∑ p ∈ M.primeFactors, (4 : ℕ) = 4 * M.primeFactors.card := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hc]
-- simp.AI include end: giuga_profile_sum_upper_bound

theorem giuga_profile_squeeze (M : ℕ) (hodd : Odd M) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4) :
    3 * M.primeFactors.card * M.primeFactors.card ≤ 4 * M + 5 * M.primeFactors.card := by
  have hlow := giuga_profile_sum_lower_bound M hsq hM hderiv
  have hup := giuga_profile_sum_upper_bound M hodd hsq hM hderiv
  set T := ∑ p ∈ M.primeFactors, (M / p + 4) / p with hT
  have hdiv := Nat.div_add_mod (M.primeFactors.card * (M.primeFactors.card + 1)) 2
  have hmod := Nat.mod_lt (M.primeFactors.card * (M.primeFactors.card + 1)) (by norm_num : 0 < 2)
  have h1 : M.primeFactors.card * (M.primeFactors.card + 1) ≤ 2 * T + 1 := by omega
  have ha : 6 * (M.primeFactors.card * (M.primeFactors.card + 1)) ≤ 12 * T + 6 := by
    have h := Nat.mul_le_mul_left 6 h1
    omega
  have hb : 12 * T ≤ 8 * M - 16 + 16 * M.primeFactors.card := by
    have h := Nat.mul_le_mul_left 4 hup
    omega
  have h3 : 3 * (M.primeFactors.card * (M.primeFactors.card + 1))
      = 3 * M.primeFactors.card * M.primeFactors.card + 3 * M.primeFactors.card := by ring
  omega
-- simp.AI include end: giuga_profile_squeeze

-- simp.AI include begin: giuga_branch_card_ge_990 sha256=6f4de4d491514b880f6bd1483a2a12a71cdf669d1d02bc8bf51edfb0ca8069be
-- simp.AI include begin: giuga_branch_card_ge_989 sha256=5ede23db018ff3469b08efc9d9e6e58940c19551621430ad16215dd9090ede7e
theorem giuga_branch_M_lower_numeric (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : 733838 ≤ M := by
  have squeeze := giuga_profile_squeeze M hodd hsq hM h
  have hk := giuga_branch_card_ge_990 M hsq hM hodd h
  obtain ⟨d, hd⟩ : ∃ d, M.primeFactors.card = 990 + d :=
    ⟨M.primeFactors.card - 990, by omega⟩
  have hbound : 5 * (990 + d) + 2935350 ≤ 3 * (990 + d) * (990 + d) := by nlinarith
  rw [hd] at squeeze
  have hge : 2935350 ≤ 4 * M := by omega
  omega
-- simp.AI include end: giuga_branch_M_lower_numeric

-- simp.AI include begin: giuga_branch_card1412_small_prime_mem_9100 sha256=195ceeea7d4521058eba3d8740f8af9179c8b4fac9913adcdd92eef1483525ad
-- giuga_branch_card1412_small_prime_mem_9100

-- simp.AI include begin: giuga_branch_card1412_small_prime_mem_8700 sha256=5cce58071b931f04cb00b82c3a7dc4c46c4c17168f2c893c0de7c475f6c4e684
-- giuga_branch_card1412_small_prime_mem_8700

-- simp.AI include begin: giuga_branch_recip_gt_ceiling sha256=be112c63ff7a1c517aa07ef795e36356b2b3a4d76906e46faf3ed458998f1cec
-- The reciprocal sum of a branch M lies strictly above 2 - 4/981075.

-- simp.AI include begin: giuga_branch_M_upper_of_recip_ceiling sha256=cbdc09882dba8c452cf7b9476c3ffb845fbc2d40dd9d4da3cd1a7e59a765799a
-- Upper bound bridge: any strict reciprocal ceiling S < 2 caps M by 4/(2-S).

-- simp.AI include begin: giuga_branch_recip_sum_bound sha256=078429da3265c8acec33a4af15055c114f1acf75a32ef89676000ec25fe18e95
theorem giuga_second_prime_pow_le (M r p : ℕ) (hsq : Squarefree M)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    p ^ (M.primeFactors.card - 1) ≤ M / r := by
  have hs : ∀ q ∈ M.primeFactors.erase r, p ≤ q := by
    intro q hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact hsecond q hmem hne
  have hpow : p ^ (M.primeFactors.erase r).card ≤ ∏ q ∈ M.primeFactors.erase r, q :=
    pow_card_le_prod_aux (M.primeFactors.erase r) p hs
  have hcard : (M.primeFactors.erase r).card = M.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hr
  rw [hcard] at hpow
  have hprod : r * ∏ q ∈ M.primeFactors.erase r, q = M := by
    have h := Finset.mul_prod_erase M.primeFactors (fun q => q) hr
    exact h.trans (prod_primeFactors_squarefree M hsq).symm
  have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  have hrM : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hdivmul : M / r * r = M := Nat.div_mul_cancel hrM
  have hprodcomm : (∏ q ∈ M.primeFactors.erase r, q) * r = M := by
    rw [mul_comm, hprod]
  have hdiv : M / r = ∏ q ∈ M.primeFactors.erase r, q :=
    Nat.eq_of_mul_eq_mul_right hrpos (by rw [hdivmul, hprodcomm])
  rw [hdiv]
  exact hpow
-- simp.AI include end: giuga_second_prime_pow_le

theorem giuga_branch_cofactor_ge_five_pow (M r p : ℕ) (hM : 12 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors) (hne : p ≠ r)
    (hleast : ∀ q ∈ M.primeFactors, r ≤ q)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    5 ^ (M.primeFactors.card - 1) ≤ M / r := by
  have h1 := giuga_second_prime_pow_le M r p hsq hr hp hsecond
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrne2 : r ≠ 2 := by
    intro h2
    subst h2
    have hd : 2 ∣ M := Nat.dvd_of_mem_primeFactors hr
    have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hone : M % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hr3 : 3 ≤ r := by have := hrprime.two_le; omega
  have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hrle : r ≤ p := hleast p hp
  have hlt : r < p := lt_of_le_of_ne hrle (Ne.symm hne)
  have hpne4 : p ≠ 4 := by
    intro h4
    rw [h4] at hpr
    norm_num at hpr
  have hp5 : 5 ≤ p := by have := hpr.two_le; omega
  have h5 : 5 ^ (M.primeFactors.card - 1) ≤ p ^ (M.primeFactors.card - 1) :=
    Nat.pow_le_pow_left hp5 _
  exact le_trans h5 h1
-- simp.AI include end: giuga_branch_cofactor_ge_five_pow

theorem giuga_branch_M_ge_three_mul_five_pow_card (M r p : ℕ) (hM : 12 ≤ M) (hodd : Odd M)
    (hsq : Squarefree M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors) (hne : p ≠ r)
    (hleast : ∀ q ∈ M.primeFactors, r ≤ q)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    3 * 5 ^ (M.primeFactors.card - 1) ≤ M := by
  have hcof := giuga_branch_cofactor_ge_five_pow M r p hM hodd hsq hderiv hr hp hne hleast hsecond
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr2 : r ≠ 2 := by
    intro h2
    subst h2
    have hd : 2 ∣ M := Nat.dvd_of_mem_primeFactors hr
    have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hone : M % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hr3 : 3 ≤ r := by have := hrprime.two_le; omega
  have hrM : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hdiv : M / r * r = M := Nat.div_mul_cancel hrM
  have hmul : 3 * 5 ^ (M.primeFactors.card - 1) ≤ r * (M / r) :=
    Nat.mul_le_mul hr3 hcof
  have hrcomm : r * (M / r) = M := by rw [mul_comm, hdiv]
  calc 3 * 5 ^ (M.primeFactors.card - 1) ≤ r * (M / r) := hmul
    _ = M := hrcomm
-- simp.AI include end: giuga_branch_M_ge_three_mul_five_pow_card

theorem giuga_branch_card1412_prime_le_15594 (M q : ℕ)
    (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)
    (hcard : M.primeFactors.card = 1412)
    (hqmem : q ∈ M.primeFactors) :
    q ≤ 15594 := by
  by_contra hqnot
  have hqgt : 15594 < q := by omega
  have h3mem : 3 ∈ M.primeFactors :=
    giuga_branch_card1412_small_prime_mem_9100 M 3 hM hodd hsq h hcard
      (by norm_num : Nat.Prime 3) (by norm_num) (by norm_num)
  have h5mem : 5 ∈ M.primeFactors :=
    giuga_branch_card1412_small_prime_mem_9100 M 5 hM hodd hsq h hcard
      (by norm_num : Nat.Prime 5) (by norm_num) (by norm_num)
  have hM733 : 733838 ≤ M :=
    giuga_branch_M_lower_numeric M hsq hM hodd h
  have hM12 : 12 ≤ M := by omega
  have hleast : ∀ r ∈ M.primeFactors, 3 ≤ r := by
    intro r hr
    have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    have hr2 : 2 ≤ r := hpr.two_le
    have hrne2 : r ≠ 2 :=
      hodd.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
    omega
  have hsecond : ∀ r ∈ M.primeFactors, r ≠ 3 → 5 ≤ r := by
    intro r hr hr3
    have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    have hr2 : 2 ≤ r := hpr.two_le
    have hrne2 : r ≠ 2 :=
      hodd.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
    have hge4 : 4 ≤ r := by omega
    by_contra hlt5
    have hr4 : r = 4 := by omega
    subst r
    norm_num at hpr
  have hMbig : 3 * 5 ^ (M.primeFactors.card - 1) ≤ M :=
    giuga_branch_M_ge_three_mul_five_pow_card M 3 5 hM12 hodd hsq h
      h3mem h5mem (by norm_num) hleast hsecond
  have hMbig' : 3 * 5 ^ 1411 ≤ M := by
    simpa [hcard] using hMbig
  have hpow : 5 ^ 15 ≤ 5 ^ 1411 := by
    exact Nat.pow_le_pow_right (by norm_num : 1 ≤ (5 : ℕ))
      (by norm_num : 15 ≤ 1411)
  have hbig15 : 10000000000 ≤ 3 * 5 ^ 15 := by norm_num
  have hM10 : 10000000000 ≤ M := by
    calc
      10000000000 ≤ 3 * 5 ^ 15 := hbig15
      _ ≤ 3 * 5 ^ 1411 := Nat.mul_le_mul_left 3 hpow
      _ ≤ M := hMbig'
  have hrecip := giuga_branch_recip_sum_bound M hM hsq h
  let T := M.primeFactors.erase q
  have hTcard : T.card ≤ 1411 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hqmem, hcard]
  have hTprime : ∀ p ∈ T, Nat.Prime p := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hT2 : ∀ p ∈ T, p ≠ 2 := by
    intro p hp
    exact hodd.ne_two_of_dvd_nat
      (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hp).2)
  have hTsum := sum_inv_odd_prime_envelope 1411 T hTprime hT2 hTcard
  have hsplit := Finset.add_sum_erase (M.primeFactors)
    (fun p : ℕ => (p : ℚ)⁻¹) hqmem
  have hqgeN : 15595 ≤ q := by omega
  have hinv : (q : ℚ)⁻¹ ≤ (15595 : ℚ)⁻¹ := by
    have hqq : (15595 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqgeN
    exact inv_anti₀ (by norm_num : (0 : ℚ) < 15595) hqq
  have hsum_lt : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      < (15595 : ℚ)⁻¹ + 199993587 / 100000000 := by
    calc
      ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ =
          (q : ℚ)⁻¹ + ∑ p ∈ T, (p : ℚ)⁻¹ := by
        simpa [T] using hsplit.symm
      _ ≤ (15595 : ℚ)⁻¹ + ∑ i ∈ Finset.range 1411,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := by
        exact add_le_add hinv hTsum
      _ < (15595 : ℚ)⁻¹ + 199993587 / 100000000 := by
        have hS := sum_inv_odd_prime_range_1411_lt_199993587
        linarith
  have hsum_lt2 : 2 - 4 / (M : ℚ)
      < (15595 : ℚ)⁻¹ + 199993587 / 100000000 := by
    rwa [hrecip] at hsum_lt
  have hnum : (15595 : ℚ)⁻¹ + 199993587 / 100000000
      < 2 - 4 / (10000000000 : ℚ) := by
    norm_num
  have hMgeQ : (10000000000 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM10
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have hMposN : 0 < M := by omega
    exact_mod_cast hMposN
  have h4le : 4 / (M : ℚ) ≤ 4 / (10000000000 : ℚ) := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hMgeQ
  have hlow : 2 - 4 / (10000000000 : ℚ) ≤ 2 - 4 / (M : ℚ) := by
    linarith
  linarith
-- simp.AI include end: giuga_branch_card1412_prime_le_15594

-- simp.AI include begin: filter_card_odd_primes_9100 sha256=3af6128997985d24905bf5f44bd84970031b170abec88a9f46e98c7c4cfa26cb
theorem smallOK2_of_prime2 {n : ℕ} (hn : Nat.Prime n) : smallOK2 n = true := by
  unfold smallOK2
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  refine ⟨hn.two_le, ?_⟩
  intro p hp
  rw [decide_eq_true_iff]
  obtain ⟨hp2, hp108⟩ := spList2_bounds hp
  by_cases hpn : n = p
  · exact Or.inr hpn
  · left
    intro hmod
    have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have h1 : p = 1 ∨ p = n := (Nat.dvd_prime hn).mp hdvd
    rcases h1 with h | h
    · omega
    · exact hpn h.symm

theorem prime_of_smallOK2_2 {n : ℕ} (hn : n ≤ 11789) (h : smallOK2 n = true) : Nat.Prime n := by
  rw [Nat.prime_def_lt]
  unfold smallOK2 at h
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  refine ⟨h2, ?_⟩
  have key : ∀ q : ℕ, 2 ≤ q → q ≤ 108 → q ∣ n → q ≠ n → False := by
    intro q hq2 hq108 hqdvd hqne
    have hmem : q ∈ spList2 := spList2_mem hq2 hq108
    have hcond := hall q hmem
    rw [decide_eq_true_iff] at hcond
    rcases hcond with hmod | heq
    · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hqdvd)
    · exact hqne heq.symm
  intro m hmlt hmdvd
  by_contra hm1
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hmdvd
    have hzero : n = 0 := Nat.eq_zero_of_zero_dvd hmdvd
    omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 from hm1)
  have hpdm : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
  have pdvd : p ∣ n := dvd_trans hpdvd hmdvd
  have plt : p < n := lt_of_le_of_lt hpdm hmlt
  have hp2 : 2 ≤ p := hpprime.two_le
  by_cases hp108 : p ≤ 108
  · exact key p hp2 hp108 pdvd (by omega)
  · have hp109 : 109 ≤ p := by omega
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' pdvd
    have hdiv2 : 2 ≤ n / p := by
      have hpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) pdvd) hpprime.pos
      by_contra hlt
      have h1 : n / p = 1 := by omega
      rw [h1, mul_one] at hmul
      omega
    have hdiv108 : n / p ≤ 108 := by
      have hle : 109 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right (n / p) hp109
      rw [hmul] at hle
      omega
    obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd (show n / p ≠ 1 by omega)
    have hq2 : 2 ≤ q := hqprime.two_le
    have hqle : q ≤ n / p := Nat.le_of_dvd (by omega) hqdvd
    have hq108 : q ≤ 108 := le_trans hqle hdiv108
    have hqdn : q ∣ n := by
      obtain ⟨k, hk⟩ := hqdvd
      exact ⟨p * k, by rw [← hmul, hk]; ring⟩
    have hqne : q ≠ n := by
      have hlt : n / p < n := Nat.div_lt_self (by omega) hpprime.one_lt
      omega
    exact key q hq2 hq108 hqdn hqne

theorem rfast2_iff2 (n : ℕ) : rfast2 n ↔ Nat.Prime n ∧ n ≠ 2 := by
  unfold rfast2
  by_cases hn : n ≤ 11789
  · constructor
    · rintro (⟨_, h, hne⟩ | ⟨hgt, _, _⟩)
      · exact ⟨prime_of_smallOK2_2 hn h, hne⟩
      · omega
    · rintro ⟨hp, hne⟩
      exact Or.inl ⟨hn, smallOK2_of_prime2 hp, hne⟩
  · constructor
    · rintro (⟨hle, _, _⟩ | ⟨_, hp, hne⟩)
      · omega
      · exact ⟨hp, hne⟩
    · rintro ⟨hp, hne⟩
      exact Or.inr ⟨by omega, hp, hne⟩

def pinS2 : Finset ℕ := (Finset.range 9101).filter rfast2

theorem pinS2_eq : pinS2 = (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) := by
  unfold pinS2
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hq, hr⟩
    exact ⟨hq, (rfast2_iff2 q).mp hr⟩
  · rintro ⟨hq, hp⟩
    exact ⟨hq, (rfast2_iff2 q).mpr hp⟩

theorem filter_card_odd_primes_9100 : ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).card = 1127 := by
  rw [← pinS2_eq]
  decide
-- simp.AI include end: filter_card_odd_primes_9100

-- simp.AI include begin: giuga_branch_card1412_quotient_bound_core sha256=97b6cc6abd6b8b17d7b67b56fcd688a9fbbd6cd39a8d5c96f090c3f4db94013b
theorem prod_primeFactors_squarefree_core (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem giuga_branch_card1412_quotient_bound_core (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hcard : M.primeFactors.card = 1412) (hSsub : ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)) ⊆ M.primeFactors) (hScard : ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).card = 1127) (hTle : ∀ q ∈ M.primeFactors, q ≤ 15594) : M / ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id ≤ 15594 ^ 285 := by
  set S : Finset ℕ := (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) with hS
  set T : Finset ℕ := M.primeFactors with hT
  have hSsub' : S ⊆ T := by simpa [hS, hT] using hSsub
  have hTcard' : T.card = 1412 := by simpa [hT] using hcard
  have hScard' : S.card = 1127 := by simpa [hS] using hScard
  have hUcard : (T \ S).card = 285 := by
    rw [Finset.card_sdiff]
    have hst : S ∩ T = S := Finset.inter_eq_left.mpr hSsub'
    rw [hst, hTcard', hScard']
  have hWpos : 0 < S.prod id := by
    apply Finset.prod_pos
    intro q hq
    have hqprime : Nat.Prime q := by
      have hq' := Finset.mem_filter.mp (hS ▸ hq)
      exact hq'.2.1
    exact hqprime.pos
  have hMprod : M = T.prod id := by
    rw [hT]
    simpa using (prod_primeFactors_squarefree_core M hsq)
  have hsplit : (T \ S).prod id * S.prod id = T.prod id := Finset.prod_sdiff hSsub'
  have hprod : M = S.prod id * (T \ S).prod id := by
    rw [hMprod, ← hsplit, mul_comm]
  have hdiv : M / S.prod id = (T \ S).prod id := by
    rw [hprod, Nat.mul_div_cancel_left ((T \ S).prod id) hWpos]
  have hbound : (T \ S).prod id ≤ 15594 ^ (T \ S).card := by
    have hle : (T \ S).prod id ≤ ∏ q ∈ T \ S, (15594 : ℕ) := by
      apply Finset.prod_le_prod
      intro q hq
      have hqT : q ∈ T := (Finset.mem_sdiff.mp hq).1
      have hqM : q ∈ M.primeFactors := by
        simpa [hT] using hqT
      exact hTle q hqM
    calc (T \ S).prod id ≤ ∏ q ∈ T \ S, (15594 : ℕ) := hle
      _ = 15594 ^ (T \ S).card := by simp
  have hgoal : M / S.prod id ≤ 15594 ^ 285 := by
    rw [hdiv]
    simpa [hUcard] using hbound
  simpa [hS] using hgoal
-- simp.AI include end: giuga_branch_card1412_quotient_bound_core

-- simp.AI include begin: crt_pin_residue_exists sha256=a6c5f9d15c86eba4facc048b19c494add4e3c31bf859b8e07aea0c0232eb0468
set_option exponentiation.threshold 1024

def pinInv (p u : ℕ) : ℕ := Nat.powMod u (p - 2) p
def pinC (p u : ℕ) : ℕ := (p - (4 * pinInv p u) % p) % p
def pinTerm (W p : ℕ) : ℕ :=
  let u := W / p
  pinC p u * u * pinInv p u
def pinS : Finset ℕ := (Finset.range 9101).filter rfast2
def pinR (W : ℕ) : ℕ := (∑ p ∈ pinS, pinTerm W p) % W

theorem pinS_eq : pinS = (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) := by
  unfold pinS
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hq, hr⟩
    exact ⟨hq, (rfast2_iff q).mp hr⟩
  · rintro ⟨hq, hp⟩
    exact ⟨hq, (rfast2_iff q).mpr hp⟩

theorem pinInv_spec (p u : ℕ) (hp : Nat.Prime p) (h : ¬ p ∣ u) :
    (u * pinInv p u) % p = 1 := by
  have hcop : u.Coprime p := (hp.coprime_iff_not_dvd.mpr h).symm
  have hpin : pinInv p u = u ^ (p - 2) % p := by
    unfold pinInv
    exact Nat.powMod_def u (p - 2) p
  have h1 : u * pinInv p u ≡ u * u ^ (p - 2) [MOD p] := by
    rw [hpin]
    apply Nat.ModEq.mul_left
    exact Nat.mod_modEq (u ^ (p - 2)) p
  have hexp : u * u ^ (p - 2) = u ^ (p - 1) := by
    have hpe : p - 1 = (p - 2) + 1 := by have := hp.two_le; omega
    rw [hpe, pow_succ]
    ring
  rw [hexp] at h1
  have h2 : u ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  have h3 : u * pinInv p u ≡ 1 [MOD p] := h1.trans h2
  have h4 : (u * pinInv p u) % p = 1 % p := h3
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.two_le; omega)
  omega

theorem pinC_spec (p u : ℕ) (hp : 0 < p) :
    (pinC p u + 4 * pinInv p u) % p = 0 := by
  have hxlt : (4 * pinInv p u) % p < p := Nat.mod_lt _ hp
  by_cases ht : (4 * pinInv p u) % p = 0
  · have hpin : pinC p u = 0 := by
      unfold pinC; rw [ht, Nat.sub_zero, Nat.mod_self]
    rw [hpin, Nat.zero_add, ht]
  · have hpos : 0 < (4 * pinInv p u) % p := Nat.pos_of_ne_zero ht
    have hlt : p - (4 * pinInv p u) % p < p := Nat.sub_lt hp hpos
    have hpin : pinC p u = p - (4 * pinInv p u) % p := by
      unfold pinC; rw [Nat.mod_eq_of_lt hlt]
    rw [hpin]
    have hd : p ∣ (4 * pinInv p u) - (4 * pinInv p u) % p := Nat.dvd_sub_mod _
    have heq : p - (4 * pinInv p u) % p + 4 * pinInv p u = p + ((4 * pinInv p u) - (4 * pinInv p u) % p) := by
      have hle : (4 * pinInv p u) % p ≤ 4 * pinInv p u := Nat.mod_le _ _
      omega
    rw [heq]
    exact Nat.mod_eq_zero_of_dvd (dvd_add (dvd_refl p) hd)

theorem pinS_ne_zero : pinS.prod id ≠ 0 := by
  unfold pinS
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact ((rfast2_iff p).mp (Finset.mem_filter.mp hp).2).1.ne_zero

theorem pinS_squarefree : Squarefree (pinS.prod id) := by
  set W := pinS.prod id with hW
  have hpf : W.primeFactors = pinS := by
    ext q
    constructor
    · intro hq
      have hqq : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
      have hdvd : q ∣ W := Nat.dvd_of_mem_primeFactors hq
      have hdvd' : q ∣ pinS.prod id := by rw [← hW]; exact hdvd
      obtain ⟨a, ha, hqa⟩ := Prime.exists_mem_finset_dvd hqq.prime hdvd'
      have hap : Nat.Prime a := ((rfast2_iff a).mp (Finset.mem_filter.mp ha).2).1
      have hqeq : q = a := (Nat.prime_dvd_prime_iff_eq hqq hap).mp hqa
      rw [hqeq]
      exact ha
    · intro hq
      have hqp : Nat.Prime q := ((rfast2_iff q).mp (Finset.mem_filter.mp hq).2).1
      have hdvd : q ∣ W := by rw [hW]; exact Finset.dvd_prod_of_mem id hq
      exact (Nat.mem_primeFactors).mpr ⟨hqp, hdvd, by rw [hW]; exact pinS_ne_zero⟩
  have hWeq : W = ∏ p ∈ W.primeFactors, p := by rw [hpf, hW]; rfl
  rw [hWeq]
  exact Nat.squarefree_prod_primeFactors W

theorem mod_mod_of_dvd (a W p : ℕ) (hpW : p ∣ W) :
    (a % W) % p = a % p := by
  have hEq : W * (a / W) + a % W = a := Nat.div_add_mod a W
  have h1 : (W * (a / W) + a % W) % p = (a % W) % p := by
    rw [Nat.add_mod]
    obtain ⟨k, hk⟩ := hpW
    have hm : (W * (a / W)) % p = 0 := by
      rw [hk, Nat.mul_assoc, Nat.mul_mod_right]
    rw [hm, Nat.zero_add, Nat.mod_mod]
  rw [hEq] at h1
  exact h1.symm

theorem sum_mod_single (S : Finset ℕ) (p : ℕ) (hp : p ∈ S) (f : ℕ → ℕ)
    (hd : ∀ q ∈ S, q ≠ p → p ∣ f q) :
    (∑ q ∈ S, f q) % p = f p % p := by
  have hdvd_erase : p ∣ ∑ q ∈ S.erase p, f q := by
    apply Finset.dvd_sum
    intro q hq
    exact hd q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1
  have hsplit := Finset.sum_erase_add S f hp
  rw [← hsplit, Nat.add_mod]
  have h0 : (∑ q ∈ S.erase p, f q) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd_erase
  rw [h0, Nat.zero_add, Nat.mod_mod]

theorem pin_congruence (p : ℕ) (hp : p ∈ pinS) :
    p ∣ (pinS.prod id / p) * pinR (pinS.prod id) + 4 := by
  have hpinfo := (rfast2_iff p).mp (Finset.mem_filter.mp hp).2
  have hpprime : Nat.Prime p := hpinfo.1
  have hpW0 : p ∣ pinS.prod id := Finset.dvd_prod_of_mem id hp
  set W := pinS.prod id with hW
  set u := W / p with hu
  have hpW : p ∣ W := hpW0
  have hWsplit : W = p * u := (Nat.mul_div_cancel' hpW).symm
  have hndvdu : ¬ p ∣ u := by
    intro hd
    have hsq := pinS_squarefree
    have hpp : p * p ∣ W := by rw [hWsplit]; exact mul_dvd_mul_left p hd
    exact ((Nat.squarefree_iff_prime_squarefree.mp hsq) p hpprime) hpp
  have hu_mul : (u * pinInv p u) % p = 1 := pinInv_spec p u hpprime hndvdu
  have hR_mod : pinR W % p = (∑ q ∈ pinS, pinTerm W q) % p := by
    unfold pinR
    exact mod_mod_of_dvd _ W p hpW
  have hsum_mod : (∑ q ∈ pinS, pinTerm W q) % p = pinTerm W p % p := by
    refine sum_mod_single pinS p hp (fun q => pinTerm W q) ?_
    intro q hqmem hqne
    have hqprime : Nat.Prime q := ((rfast2_iff q).mp (Finset.mem_filter.mp hqmem).2).1
    have hqW : q ∣ W := by rw [hW]; exact Finset.dvd_prod_of_mem id hqmem
    have hpq : ¬ p ∣ q := by
      intro hd
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp hd
      exact hqne heq.symm
    have hqfac : W = q * (W / q) := (Nat.mul_div_cancel' hqW).symm
    have hpdvd : p ∣ q * (W / q) := by rw [← hqfac]; exact hpW
    rcases (hpprime.dvd_mul).mp hpdvd with h | h
    · exact absurd h hpq
    · have hterm : pinTerm W q = pinC q (W / q) * (W / q) * pinInv q (W / q) := rfl
      rw [hterm]
      exact (h.mul_left (pinC q (W / q))).mul_right (pinInv q (W / q))
  have h1 : (u * pinTerm W p) % p = (pinC p u * u) % p := by
    have heq : u * pinTerm W p = pinC p u * u * (u * pinInv p u) := by
      unfold pinTerm
      rw [hu]
      ring
    rw [heq, Nat.mul_mod, hu_mul]
    rw [Nat.mul_one, Nat.mod_mod]
  have hCspec : (pinC p u + 4 * pinInv p u) % p = 0 := pinC_spec p u hpprime.pos
  have hExp : u * (pinC p u + 4 * pinInv p u) = pinC p u * u + 4 * (u * pinInv p u) := by ring
  have h2 : (pinC p u * u + 4 * (u * pinInv p u)) % p = 0 := by
    rw [← hExp, Nat.mul_mod, hCspec]
    simp
  have hb : (4 * (u * pinInv p u)) % p = 4 % p := by
    rw [Nat.mul_mod, hu_mul, Nat.mul_one, Nat.mod_mod]
  have hCu4 : (pinC p u * u + 4) % p = 0 := by
    have s1 : (pinC p u * u + 4) % p
        = ((pinC p u * u) % p + 4 % p) % p := Nat.add_mod _ _ p
    have s2 : ((pinC p u * u) % p + 4 % p) % p
        = ((pinC p u * u) % p + (4 * (u * pinInv p u)) % p) % p := by rw [hb]
    have s3 : ((pinC p u * u) % p + (4 * (u * pinInv p u)) % p) % p
        = (pinC p u * u + 4 * (u * pinInv p u)) % p := (Nat.add_mod _ _ p).symm
    rw [s1, s2, s3, h2]
  have h4 : (u * pinTerm W p + 4) % p = 0 := by
    have s1 : (u * pinTerm W p + 4) % p
        = ((u * pinTerm W p) % p + 4 % p) % p := Nat.add_mod _ _ p
    have s2 : ((u * pinTerm W p) % p + 4 % p) % p
        = ((pinC p u * u) % p + 4 % p) % p := by rw [h1]
    have s3 : ((pinC p u * u) % p + 4 % p) % p
        = (pinC p u * u + 4) % p := (Nat.add_mod _ _ p).symm
    rw [s1, s2, s3, hCu4]
  have hRterm : pinR W % p = pinTerm W p % p := hR_mod.trans hsum_mod
  have hfinal : (u * pinR W + 4) % p = 0 := by
    have hh : (u * pinR W) % p = (u * pinTerm W p) % p := by
      calc (u * pinR W) % p
          = (u % p) * (pinR W % p) % p := Nat.mul_mod _ _ p
        _ = (u % p) * (pinTerm W p % p) % p := by rw [hRterm]
        _ = (u * pinTerm W p) % p := (Nat.mul_mod _ _ p).symm
    have s1 : (u * pinR W + 4) % p
        = ((u * pinR W) % p + 4 % p) % p := Nat.add_mod _ _ p
    have s2 : ((u * pinR W) % p + 4 % p) % p
        = ((u * pinTerm W p) % p + 4 % p) % p := by rw [hh]
    have s3 : ((u * pinTerm W p) % p + 4 % p) % p
        = (u * pinTerm W p + 4) % p := (Nat.add_mod _ _ p).symm
    rw [s1, s2, s3, h4]
  exact Nat.dvd_of_mod_eq_zero hfinal

theorem crt_pin_residue_exists :
    ∃ R : ℕ,
      (∀ p ∈ (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2),
        p ∣ (((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id / p) * R + 4) ∧
      R < ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id ∧
      15594 ^ 285 < R := by
  refine ⟨pinR (pinS.prod id), ?_, ?_, ?_⟩
  · intro p hp
    rw [← pinS_eq] at hp ⊢
    exact pin_congruence p hp
  · rw [← pinS_eq]
    unfold pinR
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero pinS_ne_zero)
  · decide
-- simp.AI include end: crt_pin_residue_exists

-- simp.AI include begin: giuga_branch_card1412_pin_contradiction sha256=a02c2526df33191361509c2f0aecc11b6162c945d145d3b08f468464dbde4cd2
-- card=1412 pin contradiction: dependency declarations staged below

-- simp.AI include begin: giuga_branch_pin_cofactor_congruence sha256=286ad1ad6b03d31116fa414b0424818132f968557d014de1ef6cacd62d620a49
-- simp.AI include begin: dvd_div_add_four_of_deriv_eq_two_mul_sub_four sha256=185f53dfa856e36891b512ad466b9732eb00a9e9f0d6178feb9a6fdc0146d5b4
-- assembly: include the congruence lemma first

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
theorem giuga_branch_pin_cofactor_congruence
    (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hforced : ∀ q, q ∈ (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) → q ∈ M.primeFactors)
    (p : ℕ) (hp : p ∈ (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)) :
    p ∣ ((((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id) / p) *
        (M / (((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id)) + 4 := by
  set S : Finset ℕ := (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) with hS
  set W : ℕ := S.prod id with hW
  have hpS : p ∈ S := hp
  have hpprime : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
  have hppos : 0 < p := hpprime.pos
  have hsub : S ⊆ M.primeFactors := by
    intro q hq
    have hq' : q ∈ (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) := by
      rw [hS] at hq
      exact hq
    exact hforced q hq'
  have hWdvd : W ∣ M := by
    have h1 : W ∣ ∏ q ∈ M.primeFactors, q := by
      rw [hW]
      exact Finset.prod_dvd_prod_of_subset S M.primeFactors id hsub
    rw [prod_primeFactors_squarefree M hsq]
    exact h1
  have hM_eq : M = W * (M / W) := (Nat.mul_div_cancel' hWdvd).symm
  have hpdivW : p ∣ W := by
    rw [hW]
    exact Finset.dvd_prod_of_mem id hpS
  have hWsplit : W = p * (W / p) := (Nat.mul_div_cancel' hpdivW).symm
  have hMp : M / p = (W / p) * (M / W) := by
    have hMfac : M = p * ((W / p) * (M / W)) := by
      calc
        M = W * (M / W) := hM_eq
        _ = (p * (W / p)) * (M / W) := by rw [← hWsplit]
        _ = p * ((W / p) * (M / W)) := by ring
    conv_lhs => rw [hMfac]
    exact Nat.mul_div_cancel_left ((W / p) * (M / W)) hppos
  have hpM : p ∈ M.primeFactors := hforced p (by simpa [hS] using hpS)
  have hdvd := dvd_div_add_four_of_deriv_eq_two_mul_sub_four M p hsq hpM hM h
  rw [hMp] at hdvd
  exact hdvd
-- simp.AI include end: giuga_branch_pin_cofactor_congruence

-- simp.AI include begin: pin_residue_unique sha256=573fc829fc25810203a555fd3e813ffa90cb111230b7a880728ab996c1dbae18
theorem pin_residue_unique (W t1 t2 : ℕ) (hsq : Squarefree W)
    (h1 : ∀ p ∈ W.primeFactors, p ∣ (W / p) * t1 + 4)
    (h2 : ∀ p ∈ W.primeFactors, p ∣ (W / p) * t2 + 4)
    (ht1 : t1 < W) (ht2 : t2 < W) : t1 = t2 := by
  have hcop : ∀ p ∈ W.primeFactors, Nat.Coprime p (W / p) := by
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ W := Nat.dvd_of_mem_primeFactors hp
    have hndvd : ¬ p ∣ (W / p) := by
      intro hdiv
      apply (Nat.squarefree_iff_prime_squarefree.mp hsq) p hpp
      have hW : W = p * (W / p) := (Nat.mul_div_cancel' hdvd).symm
      rw [hW]
      exact mul_dvd_mul_left p hdiv
    exact hpp.coprime_iff_not_dvd.mpr hndvd
  have hdvdW : ∀ (a b : ℕ),
      (∀ p ∈ W.primeFactors, p ∣ (W / p) * a + 4) →
      (∀ p ∈ W.primeFactors, p ∣ (W / p) * b + 4) →
      W ∣ (a - b) := by
    intro a b ha hb
    have hper : ∀ p ∈ W.primeFactors, p ∣ (a - b) := by
      intro p hp
      have hA : p ∣ (W / p) * a + 4 := ha p hp
      have hB : p ∣ (W / p) * b + 4 := hb p hp
      have hsub : p ∣ ((W / p) * a + 4) - ((W / p) * b + 4) := Nat.dvd_sub hA hB
      have heq : ((W / p) * a + 4) - ((W / p) * b + 4) = (W / p) * (a - b) := by
        rw [Nat.add_sub_add_right, Nat.mul_sub_left_distrib]
      rw [heq] at hsub
      exact (hcop p hp).dvd_of_dvd_mul_left hsub
    have hprod : ∀ s : Finset ℕ, s ⊆ W.primeFactors → (∏ p ∈ s, p) ∣ (a - b) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert p t hpt ih =>
          intro hs
          rw [Finset.prod_insert hpt]
          have hpW : p ∈ W.primeFactors := hs (Finset.mem_insert_self p t)
          have ht : t ⊆ W.primeFactors := fun q hq => hs (Finset.mem_insert_of_mem hq)
          have hih : (∏ x ∈ t, x) ∣ (a - b) := ih ht
          have hpd : p ∣ (a - b) := hper p hpW
          have hcop : Nat.Coprime p (∏ x ∈ t, x) := by
            apply Nat.Coprime.prod_right
            intro q hq
            have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpW
            have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors (ht hq)
            have hne : p ≠ q := by
              intro he
              apply hpt
              rw [he]
              exact hq
            exact hpp.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd))
          exact hcop.mul_dvd_of_dvd_of_dvd hpd hih
    rw [prod_primeFactors_squarefree W hsq]
    exact hprod W.primeFactors (Finset.Subset.refl _)
  rcases le_total t2 t1 with hle | hle
  · have hdiv := hdvdW t1 t2 h1 h2
    have hzero : t1 - t2 = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiv (lt_of_le_of_lt (Nat.sub_le t1 t2) ht1)
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp hzero) hle
  · have hdiv := hdvdW t2 t1 h2 h1
    have hzero : t2 - t1 = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdiv (lt_of_le_of_lt (Nat.sub_le t2 t1) ht2)
    exact le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hzero)
-- simp.AI include end: pin_residue_unique

-- simp.AI include begin: giuga_branch_card1412_small_prime_mem_9100 sha256=195ceeea7d4521058eba3d8740f8af9179c8b4fac9913adcdd92eef1483525ad
-- giuga_branch_card1412_small_prime_mem_9100

-- simp.AI include begin: giuga_branch_card1412_small_prime_mem_8700 sha256=5cce58071b931f04cb00b82c3a7dc4c46c4c17168f2c893c0de7c475f6c4e684
-- giuga_branch_card1412_small_prime_mem_8700

-- simp.AI include begin: giuga_branch_recip_gt_ceiling sha256=be112c63ff7a1c517aa07ef795e36356b2b3a4d76906e46faf3ed458998f1cec
-- The reciprocal sum of a branch M lies strictly above 2 - 4/981075.

-- simp.AI include begin: giuga_branch_M_upper_of_recip_ceiling sha256=cbdc09882dba8c452cf7b9476c3ffb845fbc2d40dd9d4da3cd1a7e59a765799a
-- Upper bound bridge: any strict reciprocal ceiling S < 2 caps M by 4/(2-S).

-- simp.AI include begin: giuga_branch_recip_sum_bound sha256=078429da3265c8acec33a4af15055c114f1acf75a32ef89676000ec25fe18e95
theorem giuga_branch_card1412_pin_contradiction
    (M R : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)
    (hcard : M.primeFactors.card = 1412)
    (hcongR : ∀ p ∈ (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2),
        p ∣ (((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id / p) * R + 4)
    (hRlt : R < ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id)
    (hRgt : 15594 ^ 285 < R)
    (hle : M / ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id ≤ 15594 ^ 285) :
    False := by
  set S : Finset ℕ := (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) with hS
  set W : ℕ := S.prod id with hW
  have hforced : ∀ q, q ∈ S → q ∈ M.primeFactors := by
    intro q hq
    have hq' := Finset.mem_filter.mp (hS ▸ hq)
    exact giuga_branch_card1412_small_prime_mem_9100 M q hM hodd hsq h hcard hq'.2.1 hq'.2.2
      (by have := Finset.mem_range.mp hq'.1; omega)
  have hWne : W ≠ 0 := by
    rw [hW]
    exact (Finset.prod_pos (fun p hp => (Finset.mem_filter.mp (hS ▸ hp)).2.1.pos)).ne'
  have hpf : W.primeFactors = S := by
    ext p
    constructor
    · intro hp
      have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ W := Nat.dvd_of_mem_primeFactors hp
      have hdvd' : p ∣ S.prod id := by rw [← hW]; exact hdvd
      obtain ⟨a, ha, hpa⟩ := Prime.exists_mem_finset_dvd hpp.prime hdvd'
      have hap : Nat.Prime a := (Finset.mem_filter.mp (hS ▸ ha)).2.1
      have hpeq : p = a := (Nat.prime_dvd_prime_iff_eq hpp hap).mp hpa
      rw [hpeq]
      exact ha
    · intro hp
      have hpp : Nat.Prime p := (Finset.mem_filter.mp (hS ▸ hp)).2.1
      have hdvd : p ∣ W := by rw [hW]; exact Finset.dvd_prod_of_mem id hp
      exact (Nat.mem_primeFactors).mpr ⟨hpp, hdvd, hWne⟩
  have hsqW : Squarefree W := by
    have hWeq : W = ∏ p ∈ W.primeFactors, p := by
      rw [hpf]
      rw [hW]
      rfl
    rw [hWeq]
    exact Nat.squarefree_prod_primeFactors W
  have hcongS : ∀ p ∈ S, p ∣ (W / p) * (M / W) + 4 := by
    intro p hp
    have hp' : p ∈ (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) := hS ▸ hp
    have hpin := giuga_branch_pin_cofactor_congruence M hM hsq h hforced p hp'
    rw [← hS, ← hW] at hpin
    exact hpin
  have hcongSW : ∀ p ∈ W.primeFactors, p ∣ (W / p) * (M / W) + 4 := by
    intro p hp
    exact hcongS p (hpf ▸ hp)
  have hcongRW : ∀ p ∈ W.primeFactors, p ∣ (W / p) * R + 4 := by
    intro p hp
    exact hcongR p (hpf ▸ hp)
  have hRltW : R < W := hRlt
  have htle : M / W ≤ 15594 ^ 285 := hle
  have htltW : M / W < W := by omega
  have heq : R = M / W :=
    pin_residue_unique W R (M / W) hsqW hcongRW hcongSW hRltW htltW
  omega
-- simp.AI include end: giuga_branch_card1412_pin_contradiction

theorem giuga_branch_card1412_false (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) (hcard : M.primeFactors.card = 1412) : False := by
  have hSsub : ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)) ⊆ M.primeFactors := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    exact giuga_branch_card1412_small_prime_mem_9100 M q hM hodd hsq h hcard hq'.2.1 hq'.2.2
      (by have := Finset.mem_range.mp hq'.1; omega)
  have hTle : ∀ q ∈ M.primeFactors, q ≤ 15594 := by
    intro q hq
    exact giuga_branch_card1412_prime_le_15594 M q hM hodd hsq h hcard hq
  have hle := giuga_branch_card1412_quotient_bound_core M hM hsq hcard hSsub filter_card_odd_primes_9100 hTle
  obtain ⟨R, hcongR, hRlt, hRgt⟩ := crt_pin_residue_exists
  exact giuga_branch_card1412_pin_contradiction M R hM hodd hsq h hcard hcongR hRlt hRgt hle
-- simp.AI include end: giuga_branch_card1412_false

theorem giuga_branch_card_ge_1414 (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : 1414 ≤ M.primeFactors.card := by
  have hge : 1412 ≤ M.primeFactors.card := giuga_branch_card_ge_1412 M hsq hM hodd h
  have hev : Even M.primeFactors.card := giuga_branch_card_even M hM hodd hsq h
  by_contra hlt
  have hle : M.primeFactors.card ≤ 1413 := by omega
  have hcard : M.primeFactors.card = 1412 := by
    obtain ⟨k, hk⟩ := hev
    omega
  exact giuga_branch_card1412_false M hM hodd hsq h hcard
