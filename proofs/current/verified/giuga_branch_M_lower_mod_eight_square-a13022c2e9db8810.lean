-- defect-cofactor spacing proof

-- simp.AI include begin: giuga_profile_sum_upper_bound sha256=6e5dde7b905478892ec2a34d1d9b0e0d03dbbc12718c365464dea0f03c7ad50c
-- simp.AI include begin: dvd_div_add_four_of_deriv_eq_two_mul_sub_four sha256=185f53dfa856e36891b512ad466b9732eb00a9e9f0d6178feb9a6fdc0146d5b4
-- assembly: include the congruence lemma first

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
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

-- simp.AI include begin: giuga_branch_defect_cofactor_mod_eight sha256=fad11febc42a46e5f677ba866778000c471015b54d1009d4ae165f53033e53eb
-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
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
-- simp.AI include end: giuga_prime_dvd_cofactor_plus_four

theorem giuga_branch_defect_cofactor_mod_eight (M p : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (hp : p ∈ M.primeFactors) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : ((M / p + 4) / p) % 8 = (M + 4) % 8 := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hMxp : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
  have hp_not_two : p ≠ 2 := by
    intro hp2
    subst p
    obtain ⟨c, hc⟩ := hp_dvd
    rcases hodd with ⟨k, hk⟩
    omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_not_two
  have hcoef : p ∣ (M / p + 4) := giuga_prime_dvd_cofactor_plus_four M p hM hsq hp h
  have hpc : p * ((M / p + 4) / p) = M / p + 4 := Nat.mul_div_cancel' hcoef
  have hp2mod : p ^ 2 % 8 = 1 := by
    obtain ⟨t, ht⟩ := Nat.eight_dvd_sq_sub_one_of_odd hp_odd
    have hppos : 0 < p := by have := hp_prime.two_le; omega
    have hp2ge : 1 ≤ p ^ 2 := Nat.succ_le_of_lt (pow_pos hppos 2)
    have hp2eq : p ^ 2 = 8 * t + 1 := by
      have hsub := Nat.sub_add_cancel hp2ge
      rw [ht] at hsub
      exact hsub.symm
    rw [hp2eq]
    omega
  let t := (M / p + 4) / p
  have hmul : p ^ 2 * t = M + 4 * p := by
    calc
      p ^ 2 * t = p * (p * t) := by ring
      _ = p * (M / p + 4) := by rw [hpc]
      _ = p * (M / p) + 4 * p := by ring
      _ = M + 4 * p := by rw [hMxp]
  have hleft : (p ^ 2 * t) % 8 = t % 8 := by
    rw [Nat.mul_mod, hp2mod, one_mul, Nat.mod_mod]
  have h4p : (4 * p) % 8 = 4 := by
    obtain ⟨k, hk⟩ := hp_odd
    rw [hk]
    omega
  have hright : (M + 4 * p) % 8 = (M + 4) % 8 := by
    calc
      (M + 4 * p) % 8 = (M % 8 + (4 * p) % 8) % 8 := Nat.add_mod _ _ _
      _ = (M % 8 + 4) % 8 := by rw [h4p]
      _ = (M + 4) % 8 := by simpa using (Nat.add_mod M 4 8).symm
  have hmeq : (p ^ 2 * t) % 8 = (M + 4 * p) % 8 := by rw [hmul]
  calc
    t % 8 = (p ^ 2 * t) % 8 := hleft.symm
    _ = (M + 4 * p) % 8 := hmeq
    _ = (M + 4) % 8 := hright
-- simp.AI include end: giuga_branch_defect_cofactor_mod_eight

-- simp.AI include begin: giuga_branch_defect_value_injective sha256=e1776b4eb18ff326b78ec22ff8127705d8ec226dfa51fcc22942336b1a7bff1c
-- simp.AI include begin: giuga_prime_dvd_cofactor_add_four sha256=132ba86bff4cebf54a85569c5ce730c58ee5344b09b1d443e92a150a4fbf10b9
-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
theorem giuga_prime_dvd_cofactor_add_four (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    ∀ p ∈ M.primeFactors, p ∣ (M / p + 4) := by
  intro p hp
  exact giuga_prime_dvd_cofactor_plus_four M p hM hsq hp hderiv
-- simp.AI include end: giuga_prime_dvd_cofactor_add_four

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


theorem giuga_branch_M_lower_mod_eight_square (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hodd : Odd M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    12 * M.primeFactors.card ^ 2 ≤ 2 * M + 16 * M.primeFactors.card := by
  have comb8 : ∀ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x) →
      (∀ x ∈ S, ∀ y ∈ S, x % 8 = y % 8) →
      4 * S.card ^ 2 ≤ (∑ x ∈ S, x) + 4 * S.card := by
    intro S
    induction S using Finset.induction_on_max with
    | empty => intro _ _; simp
    | insert a s hlt ih =>
      intro hpos hmod
      have hnotmem : a ∉ s := fun hmem => absurd (hlt a hmem) (lt_irrefl a)
      have hs : ∀ x ∈ s, 1 ≤ x := fun x hx => hpos x (Finset.mem_insert_of_mem hx)
      have hmods : ∀ x ∈ s, ∀ y ∈ s, x % 8 = y % 8 := by
        intro x hx y hy
        exact hmod x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      have hxa : ∀ x ∈ s, x % 8 = a % 8 := by
        intro x hx
        exact hmod x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s)
      let r := a % 8
      have hrepr : ∀ x ∈ s, x = r + 8 * (x / 8) := by
        intro x hx
        have hm := Nat.mod_add_div x 8
        have hxr : x % 8 = r := hxa x hx
        omega
      have hinj : Set.InjOn (fun x : ℕ => x / 8) (↑s : Set ℕ) := by
        intro x hx y hy hxy
        have hxr : x % 8 = r := hxa x hx
        have hyr : y % 8 = r := hxa y hy
        have hxy' : x / 8 = y / 8 := hxy
        calc x = r + 8 * (x / 8) := hrepr x hx
          _ = r + 8 * (y / 8) := by rw [hxy']
          _ = y := (hrepr y hy).symm
      have hsubT : s.image (fun x : ℕ => x / 8) ⊆ Finset.range (a / 8) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        refine Finset.mem_range.mpr ?_
        have hxr : x % 8 = r := hxa x hx
        have hxm := Nat.mod_add_div x 8
        have ham := Nat.mod_add_div a 8
        have hxlt : x < a := hlt x hx
        omega
      have hcardT : (s.image (fun x : ℕ => x / 8)).card = s.card :=
        Finset.card_image_of_injOn hinj
      have hn : s.card ≤ a / 8 := by
        rw [← hcardT]
        have hle := Finset.card_le_card hsubT
        simpa using hle
      have hae : 8 * s.card ≤ a := by
        have hmul : s.card * 8 ≤ a := (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).mp hn
        omega
      have ihs := ih hs hmods
      rw [Finset.card_insert_of_notMem hnotmem, Finset.sum_insert hnotmem]
      have hstep : 4 * (s.card + 1) ^ 2 = 4 * s.card ^ 2 + 8 * s.card + 4 := by ring
      rw [hstep]
      omega
  let k : ℕ → ℕ := fun p => (M / p + 4) / p
  let S : Finset ℕ := M.primeFactors.image k
  have hinj : Set.InjOn k (↑M.primeFactors : Set ℕ) := by
    intro p hp q hq heq
    exact giuga_branch_defect_value_injective M p q hsq hM h hp hq heq
  have hcardS : S.card = M.primeFactors.card :=
    Finset.card_image_of_injOn hinj
  have hsumS : (∑ x ∈ S, x) = ∑ p ∈ M.primeFactors, k p := by
    simpa [S] using Finset.sum_image (f := id) hinj
  have hposS : ∀ x ∈ S, 1 ≤ x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ M / p + 4 :=
      dvd_div_add_four_of_deriv_eq_two_mul_sub_four M p hsq hp hM h
    have hpos : 0 < M / p + 4 := by positivity
    have hle : p ≤ M / p + 4 := Nat.le_of_dvd hpos hdvd
    exact (Nat.le_div_iff_mul_le hpprime.pos).mpr (by omega)
  have hmodS : ∀ x ∈ S, ∀ y ∈ S, x % 8 = y % 8 := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    have h1 := giuga_branch_defect_cofactor_mod_eight M p hM hodd hsq hp h
    have h2 := giuga_branch_defect_cofactor_mod_eight M q hM hodd hsq hq h
    exact h1.trans h2.symm
  have key := comb8 S hposS hmodS
  rw [hcardS, hsumS] at key
  have hupper := giuga_profile_sum_upper_bound M hodd hsq hM h
  have hk : (∑ p ∈ M.primeFactors, k p)
      = ∑ p ∈ M.primeFactors, (M / p + 4) / p := rfl
  rw [hk] at key
  have h3key : 12 * M.primeFactors.card ^ 2 ≤
      3 * (∑ p ∈ M.primeFactors, (M / p + 4) / p) + 12 * M.primeFactors.card := by
    nlinarith [key]
  omega
