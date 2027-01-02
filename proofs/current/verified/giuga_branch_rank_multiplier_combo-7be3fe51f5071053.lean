-- pointwise rank form of the Giuga-branch multiplier ceiling

-- simp.AI include begin: giuga_branch_multiplier_upper sha256=d8da7f2bd0aee00e933241bd69e12886d4bb063926715e21b721ebdbd274a734
-- giuga multiplier profile upper bound (new)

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

-- simp.AI include begin: giuga_branch_defect_value_injective sha256=e1776b4eb18ff326b78ec22ff8127705d8ec226dfa51fcc22942336b1a7bff1c
-- simp.AI include begin: giuga_prime_dvd_cofactor_add_four sha256=132ba86bff4cebf54a85569c5ce730c58ee5344b09b1d443e92a150a4fbf10b9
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

theorem giuga_branch_multiplier_upper (M p : ℕ) (hodd : Odd M) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) :
    6 * ((M / p + 4) / p) + 3 * (M.primeFactors.card * (M.primeFactors.card - 1))
      ≤ 2 * (2 * M - 4 + 4 * M.primeFactors.card) := by
  set f : ℕ → ℕ := fun q => (M / q + 4) / q with hf
  set c : ℕ := M.primeFactors.card with hc
  have hc1 : 1 ≤ c := by
    rw [hc]
    exact Finset.card_pos.mpr ⟨p, hp⟩
  have hval : ∀ q ∈ M.primeFactors, 1 ≤ f q := by
    intro q hq
    have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hdvd : q ∣ M / q + 4 :=
      dvd_div_add_four_of_deriv_eq_two_mul_sub_four M q hsq hq hM hderiv
    have hpos : 0 < M / q + 4 := by
      have hz := Nat.zero_le (M / q)
      omega
    have hle : q ≤ M / q + 4 := Nat.le_of_dvd hpos hdvd
    exact (Nat.le_div_iff_mul_le hqprime.pos).mpr (by omega)
  have hinj : Set.InjOn f (↑M.primeFactors : Set ℕ) := by
    intro a ha b hb heq
    exact giuga_branch_defect_value_injective M a b hsq hM hderiv ha hb heq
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
        have hcc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem h0, Finset.card_range] at hcc
        omega
      have ihm := ih hs
      rw [Finset.card_insert_of_notMem hnotmem, Finset.sum_insert hnotmem]
      have hstep : (s.card + 1) * (s.card + 1 + 1) =
          s.card * (s.card + 1) + 2 * (s.card + 1) := by ring
      rw [hstep]
      omega
  set B : Finset ℕ := M.primeFactors.erase p with hB
  have hBcard : B.card = c - 1 := by
    rw [hB, hc, Finset.card_erase_of_mem hp]
  have hinjB : Set.InjOn f (↑B : Set ℕ) := by
    intro a ha b hb heq
    have ha' : a ∈ M.primeFactors := (Finset.mem_erase.mp ha).2
    have hb' : b ∈ M.primeFactors := (Finset.mem_erase.mp hb).2
    exact hinj ha' hb' heq
  set B' : Finset ℕ := B.image f with hB'
  have hB'card : B'.card = c - 1 := by
    rw [hB', Finset.card_image_of_injOn hinjB, hBcard]
  have hB'one : ∀ x ∈ B', 1 ≤ x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    exact hval q (Finset.mem_erase.mp hq).2
  have hB'sum : ∑ x ∈ B', x = ∑ q ∈ B, f q := by
    rw [hB']
    simpa using Finset.sum_image (f := id) (s := B) hinjB
  have hlowB := comb B' hB'one
  rw [hB'sum, hB'card] at hlowB
  have hstepc : (c - 1) * (c - 1 + 1) = c * (c - 1) := by
    have hsucc : c - 1 + 1 = c := by omega
    rw [hsucc, Nat.mul_comm]
  rw [hstepc] at hlowB
  have h6 : 3 * (c * (c - 1)) ≤ 6 * ∑ q ∈ B, f q := by
    have hm := Nat.mul_le_mul_left 3 hlowB
    calc 3 * (c * (c - 1)) ≤ 3 * (2 * ∑ q ∈ B, f q) := hm
      _ = 6 * ∑ q ∈ B, f q := by ring
  have hS : ∑ q ∈ M.primeFactors, f q = f p + ∑ q ∈ B, f q := by
    rw [hB]
    exact (Finset.add_sum_erase M.primeFactors f hp).symm
  have hup := giuga_profile_sum_upper_bound M hodd hsq hM hderiv
  have hupf : 3 * ∑ q ∈ M.primeFactors, f q ≤ 2 * M - 4 + 4 * c := by
    simpa [hf, hc] using hup
  have h6S : 6 * ∑ q ∈ M.primeFactors, f q ≤ 2 * (2 * M - 4 + 4 * c) := by
    have hm := Nat.mul_le_mul_left 2 hupf
    calc 6 * ∑ q ∈ M.primeFactors, f q
        = 2 * (3 * ∑ q ∈ M.primeFactors, f q) := by ring
      _ ≤ 2 * (2 * M - 4 + 4 * c) := hm
  calc 6 * f p + 3 * (c * (c - 1))
      ≤ 6 * f p + 6 * ∑ q ∈ B, f q := add_le_add_right h6 (6 * f p)
    _ = 6 * (f p + ∑ q ∈ B, f q) := by ring
    _ = 6 * ∑ q ∈ M.primeFactors, f q := by rw [hS]
    _ ≤ 2 * (2 * M - 4 + 4 * c) := h6S
-- simp.AI include end: giuga_branch_multiplier_upper

-- simp.AI include begin: giuga_defect_rank_lower_bound sha256=091a673c7b1e00eab518aa608c403422462bb230b91699156c2b996b44cdc70e
-- giuga_defect_rank_lower_bound : order-indexed lower bound on the defect t_p = (M/p+4)/p
-- Because t is strictly antitone and each t q is a positive integer, the number of
-- prime factors q of M with p <= q is at most t p.

-- simp.AI include begin: giuga_profile_antitone sha256=440e7ec4d07a75b315ca0a5b9377589d41f7b4bf123b5f595001deb658e70213
-- giuga_profile_antitone : strict antitonicity of the defect profile t_p = (M/p+4)/p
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

theorem giuga_branch_rank_multiplier_combo (M p : ℕ) (hodd : Odd M) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4) (hp : p ∈ M.primeFactors) :
    6 * (M.primeFactors.filter (fun q => p ≤ q)).card +
      3 * (M.primeFactors.card * (M.primeFactors.card - 1))
      ≤ 2 * (2 * M - 4 + 4 * M.primeFactors.card) := by
  have h1 := giuga_branch_multiplier_upper M p hodd hsq hM hderiv hp
  have h2 := giuga_defect_rank_lower_bound M hM hsq hderiv p hp
  omega
