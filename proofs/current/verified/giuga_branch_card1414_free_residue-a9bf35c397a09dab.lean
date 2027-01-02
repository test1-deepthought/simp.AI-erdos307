import Mathlib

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

-- simp.AI include begin: giuga_branch_card1414_small_prime_mem_3580 sha256=056f91e0e6fa6ff9737257462d4bf371594f07b2d74fef60212869bdd6681c31
-- giuga_branch_card1414_small_prime_mem_3580

-- simp.AI include begin: giuga_branch_M_lower_mod_eight_square sha256=a13022c2e9db8810cb537470df3af22d3c2ce15d584e192ddb4f0a5aa4d10a50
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
-- simp.AI include end: giuga_branch_M_lower_mod_eight_square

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

-- simp.AI include begin: sum_inv_odd_prime_range_1411_lt_199993587 sha256=52678447be6de4ad5e729836afed1836d1533a5059bc36e174365a402ba57ba7
-- sum_inv_odd_prime_range_1411_lt_199993587

-- simp.AI include begin: sum_inv_odd_prime_range_1411_lt_strong sha256=4378253bebc69aff1ff7fc1705906573d98647a06ec939859239d3fc31c6d242
-- sum_inv_odd_prime_range_1411_lt_strong

-- simp.AI include begin: sum_inv_odd_prime_range_1411_lt sha256=ad15c52117ae64badcfb4a732eef8d401af048459c680fccee5d60531f54ee83
set_option maxRecDepth 400000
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

theorem giuga_branch_card1414_small_prime_mem_3580 (M q : ℕ)
    (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)
    (hcard : M.primeFactors.card = 1414)
    (hqprime : Nat.Prime q) (hqne : q ≠ 2) (hqle : q ≤ 3580) :
    q ∈ M.primeFactors := by
  have hbig : 981075 < M := by
    have hu := giuga_branch_M_lower_mod_eight_square M hsq hM hodd h
    rw [hcard] at hu
    norm_num at hu
    omega
  have hsum_eq := giuga_branch_recip_sum_bound M hM hsq h
  have hceil : (2 : ℚ) - 4 / 981075 < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
    rw [hsum_eq]
    have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
    have hlt : (4 : ℚ) / (M : ℚ) < 4 / 981075 := by
      rw [div_lt_div_iff₀ hMpos (by norm_num : (0 : ℚ) < 981075)]
      have hq1 : (981075 : ℚ) < (M : ℚ) := by exact_mod_cast hbig
      nlinarith
    linarith
  by_contra hqnot
  set T : Finset ℕ := insert q M.primeFactors with hTdef
  have hcardT : T.card = 1415 := by
    rw [hTdef, Finset.card_insert_of_notMem hqnot, hcard]
  have hTprime : ∀ p ∈ T, Nat.Prime p := by
    intro p hp
    rw [hTdef, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact hqprime
    · exact Nat.prime_of_mem_primeFactors hp
  have hTne2 : ∀ p ∈ T, p ≠ 2 := by
    intro p hp
    rw [hTdef, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact hqne
    · intro hp2
      have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
      rw [hp2] at hpdvd
      have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hpdvd
      have hodd1 : M % 2 = 1 := Nat.odd_iff.mp hodd
      omega
  have henv := sum_inv_odd_prime_envelope 1415 T hTprime hTne2 (by rw [hcardT])
  rw [hTdef, Finset.sum_insert hqnot] at henv
  have hsplit :
      (∑ i ∈ Finset.range 1415, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹)
        = (∑ i ∈ Finset.range 1411, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹)
          + (∑ j ∈ Finset.range 4,
              ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (1411 + j) : ℕ) : ℚ)⁻¹) := by
    have h := Finset.sum_range_add
      (f := fun i : ℕ => ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) 1411 4
    simpa using h
  have hinf : (Set.ofPred rfast2).Infinite := by
    have hset : Set.ofPred rfast2 = {x : ℕ | Nat.Prime x} \ {2} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
      exact rfast2_iff x
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have hc : Nat.count rfast2 11789 = 1411 := by decide
  have hnth : ∀ j ∈ Finset.range 4,
      (11789 : ℚ) ≤ ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (1411 + j) : ℕ) : ℚ) := by
    intro j hj
    have hle : 11789 ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (1411 + j) := by
      rw [nth_eq_fast2]
      have hc2 : Nat.count rfast2 11789 ≤ 1411 + j := by rw [hc]; omega
      exact (Nat.count_le_iff_le_nth hinf).mp hc2
    exact_mod_cast hle
  have hterm : ∀ j ∈ Finset.range 4,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (1411 + j) : ℕ) : ℚ)⁻¹ ≤ (11789 : ℚ)⁻¹ := by
    intro j hj
    have hpos : (0 : ℚ) < (11789 : ℚ) := by norm_num
    have hle := hnth j hj
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hpos hle
  have hsum4 : (∑ j ∈ Finset.range 4,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (1411 + j) : ℕ) : ℚ)⁻¹)
      ≤ ∑ j ∈ Finset.range 4, (11789 : ℚ)⁻¹ := Finset.sum_le_sum hterm
  have hsum4v : (∑ j ∈ Finset.range 4, (11789 : ℚ)⁻¹) = 4 * (11789 : ℚ)⁻¹ := by
    simp
  have hcert := sum_inv_odd_prime_range_1411_lt_199993587
  have hRHS : (∑ i ∈ Finset.range 1415,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹)
      < 199993587 / 100000000 + 4 * (11789 : ℚ)⁻¹ := by
    rw [hsplit]
    rw [hsum4v] at hsum4
    linarith
  have hqinv : (1 : ℚ) / 3580 ≤ (q : ℚ)⁻¹ := by
    have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hqprime.pos
    have hden : (0 : ℚ) < 3580 := by norm_num
    rw [← one_div]
    rw [div_le_div_iff₀ hden hqpos]
    have hqleQ : (q : ℚ) ≤ 3580 := by exact_mod_cast hqle
    simpa using hqleQ
  have hnum : (199993587 / 100000000 : ℚ) + 4 * (11789 : ℚ)⁻¹ - (1 : ℚ) / 3580
      < 2 - 4 / 981075 := by
    norm_num
  linarith
-- simp.AI include end: giuga_branch_card1414_small_prime_mem_3580

-- simp.AI include begin: giuga_branch_card1414_joint_residue sha256=93dd50209752442b49423b34c8253635544da1340bd0e63500bc1ddf4775bf9d
-- simp.AI include begin: giuga_branch_card1414_small_prime_mem_3580 sha256=056f91e0e6fa6ff9737257462d4bf371594f07b2d74fef60212869bdd6681c31
-- giuga_branch_card1414_small_prime_mem_3580

-- simp.AI include begin: giuga_branch_M_lower_mod_eight_square sha256=a13022c2e9db8810cb537470df3af22d3c2ce15d584e192ddb4f0a5aa4d10a50
-- defect-cofactor spacing proof

-- simp.AI include begin: giuga_profile_sum_upper_bound sha256=6e5dde7b905478892ec2a34d1d9b0e0d03dbbc12718c365464dea0f03c7ad50c
-- simp.AI include begin: dvd_div_add_four_of_deriv_eq_two_mul_sub_four sha256=185f53dfa856e36891b512ad466b9732eb00a9e9f0d6178feb9a6fdc0146d5b4
-- assembly: include the congruence lemma first

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
lemma mul_add_mod_self_general (n X r : ℕ) (hn : 0 < n) :
    (n * X + r) % n = r % n := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right n X), Nat.zero_add]
  exact Nat.mod_eq_of_lt (Nat.mod_lt r hn)

lemma two_mul_mod_eight (x : ℕ) : (2 * x) % 8 = 2 * (x % 4) := by
  have hx : x = 4 * (x / 4) + x % 4 := by
    have := Nat.div_add_mod x 4
    omega
  conv_lhs => rw [hx]
  rw [show 2 * (4 * (x / 4) + x % 4) = 8 * (x / 4) + 2 * (x % 4) by ring]
  rw [mul_add_mod_self_general 8 (x / 4) (2 * (x % 4)) (by norm_num)]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt x (by norm_num : 0 < 4); omega)

lemma add_five_shift (x : ℕ) : (2 * x + 5) % 8 = (2 * (x % 4) + 5) % 8 := by
  rw [Nat.add_mod, two_mul_mod_eight x]

lemma add_three_shift (x : ℕ) : (2 * x + 3) % 8 = (2 * (x % 4) + 3) % 8 := by
  rw [Nat.add_mod, two_mul_mod_eight x]

lemma key_mod4 (k a : ℕ) (h : (2 * k + 5) % 8 = (2 * a + 3) % 8) :
    k % 4 = (a + 3) % 4 := by
  set r := k % 4 with hr
  set s := a % 4 with hs
  have h2 : (2 * r + 5) % 8 = (2 * s + 3) % 8 := by
    rw [hr, hs, ← add_five_shift k, ← add_three_shift a]
    exact h
  have hR : r < 4 := by rw [hr]; exact Nat.mod_lt k (by norm_num)
  have hS : s < 4 := by rw [hs]; exact Nat.mod_lt a (by norm_num)
  have hgoal : (a + 3) % 4 = (s + 3) % 4 := by
    rw [Nat.add_mod, hs]
  rw [hgoal]
  interval_cases r <;> interval_cases s <;> omega

-- simp.AI include begin: giuga_branch_seventeen_stratum sha256=0f66ee8ae27b0b9415c3d99dd127fb08642b6807ee29644d350cf4d1a1d11a90
-- Stratum extension to 17: {3,5,7,11,13,17} | M gives M mod (450900450 * 289) = 52922274405.

-- simp.AI include begin: crt_modEq_mul_of_coprime sha256=101054a0cd63dabd2a2a9c4fb2a06265bd2f58ea58562ad85d7691d5a8fad125
theorem crt_modEq_mul_of_coprime (M M1 m n : ℕ) (hmn : Nat.Coprime m n)
    (h1 : M % m = M1 % m) (h2 : M % n = M1 % n) :
    M % (m * n) = M1 % (m * n) := by
  exact (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp ⟨h1, h2⟩
-- simp.AI include end: crt_modEq_mul_of_coprime

-- simp.AI include begin: giuga_branch_prime_dvd_forces_mod_sq sha256=662ee9b5ce2eb0ab18c9c520d65800a4066a6d642687be7868ae7013976fd544
theorem not_sq_dvd_of_squarefree (N s : ℕ) (hsq : Squarefree N) (hs : 2 ≤ s) : ¬ (s ^ 2 ∣ N) := by
  intro hdvd
  have hss : s * s ∣ N := by simpa [pow_two] using hdvd
  have hunit : IsUnit s := hsq s hss
  have hs1 : s = 1 := by simpa using hunit
  omega

theorem giuga_branch_prime_dvd_forces_mod_sq (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) (hp : p ∈ M.primeFactors)
    (hp5 : 5 ≤ p) :
    M % (p * p) = p * (p - 4) := by
  have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hMq : p * (M / p) = M := Nat.mul_div_cancel' hdvd
  have hco : p ∣ M / p + 4 := giuga_prime_dvd_cofactor_add_four M hsq hM hderiv p hp
  have hnsq : ¬ (p ^ 2 ∣ M) := not_sq_dvd_of_squarefree M p hsq (by omega)
  set q := M / p with hqdef
  have hndvd : ¬ (p ∣ q) := by
    intro h
    apply hnsq
    rcases h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [pow_two, ← hMq, hk]
    ring
  set t := p * (q / p) with htdef
  have hqrepr : t + q % p = q := by
    rw [htdef]
    exact Nat.div_add_mod q p
  have hlt : q % p < p := Nat.mod_lt q (by omega)
  have hne : q % p ≠ 0 := by
    intro h0
    exact hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hsum : q + 4 = t + (q % p + 4) := by omega
  have hpt : p ∣ t := by
    rw [htdef]
    exact ⟨q / p, rfl⟩
  have hp4 : p ∣ q % p + 4 := by
    have h1 : p ∣ t + (q % p + 4) := by rw [← hsum]; exact hco
    have hsub : p ∣ t + (q % p + 4) - t := Nat.dvd_sub h1 hpt
    rwa [Nat.add_sub_cancel_left] at hsub
  rcases hp4 with ⟨k, hk⟩
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hk; omega
    · exact h
  have hklt : k < 2 := by nlinarith [hk, hlt, hkpos, hp5]
  have hk1 : k = 1 := by omega
  rw [hk1, Nat.mul_one] at hk
  have hr : q % p = p - 4 := by omega
  have hqeq : q = t + (p - 4) := by omega
  have hMform : M = p * (p - 4) + (q / p) * (p * p) := by
    have h1 : M = p * q := by rw [← hMq, hqdef]
    rw [hqeq, htdef] at h1
    rw [h1]
    ring
  have hlt2 : p * (p - 4) < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  rw [hMform, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
-- simp.AI include end: giuga_branch_prime_dvd_forces_mod_sq

-- simp.AI include begin: giuga_branch_three_five_seven_eleven_thirteen_dvd_mod sha256=c1cd46dcf4600df0f8a084982f9db29262808f1b18283285c2b2d34361abcb8a
-- Stratum extension: forced primes {3,5,7,11,13} give M congruent to 166921755 mod 450900450.

-- simp.AI include begin: crt_modEq_mul_of_coprime sha256=101054a0cd63dabd2a2a9c4fb2a06265bd2f58ea58562ad85d7691d5a8fad125
theorem giuga_branch_three_dvd_M_mod_nine (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) (h3 : (3 : ℕ) ∈ M.primeFactors) : M % 9 = 6 := by
  have hdvd : (3 : ℕ) ∣ M := Nat.dvd_of_mem_primeFactors h3
  have hcong : (3 : ℕ) ∣ M / 3 + 4 := dvd_div_add_four_of_deriv_eq_two_mul_sub_four M 3 hsq h3 hM h
  obtain ⟨k, hk⟩ := hcong
  have hdiv : M = 3 * (M / 3) := by
    have := Nat.div_mul_cancel hdvd
    omega
  omega
-- simp.AI include end: giuga_branch_three_dvd_M_mod_nine

-- simp.AI include begin: giuga_branch_five_dvd_forces_mod_twentyfive sha256=b15f1cc6bfe2c062ca98d96d417759de1a9380d4718fadf5dfbf749b3c12c274
theorem giuga_branch_five_dvd_forces_mod_twentyfive (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) (h5 : 5 ∈ M.primeFactors) :
    M % 25 = 5 := by
  have hdvd5 : 5 ∣ M := Nat.dvd_of_mem_primeFactors h5
  have hco : 5 ∣ M / 5 + 4 := giuga_prime_dvd_cofactor_add_four M hsq hM hderiv 5 h5
  have hnsq : ¬ (5 ^ 2 ∣ M) := not_sq_dvd_of_squarefree M 5 hsq (by norm_num)
  have hM5 : 5 * (M / 5) = M := Nat.mul_div_cancel' hdvd5
  have hndvd : ¬ (5 ∣ M / 5) := by
    intro h
    apply hnsq
    rcases h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← hM5, hk]
    ring
  have hdivmod := Nat.div_add_mod (M / 5) 5
  have hlt : (M / 5) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hne : (M / 5) % 5 ≠ 0 := by
    intro h0
    exact hndvd (Nat.dvd_of_mod_eq_zero h0)
  rcases hco with ⟨t, ht⟩
  have hmod : (M / 5) % 5 = 1 := by omega
  have hMeq : M = 5 * (M / 5) := hM5.symm
  have hq : M / 5 = 5 * (M / 5 / 5) + 1 := by omega
  omega
-- simp.AI include end: giuga_branch_five_dvd_forces_mod_twentyfive

theorem giuga_branch_three_five_dvd_mod_225 (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors) :
    M % 225 = 105 := by
  have h9 : M % 9 = 6 := giuga_branch_three_dvd_M_mod_nine M hsq hM hderiv h3
  have h25 : M % 25 = 5 := giuga_branch_five_dvd_forces_mod_twentyfive M hM hsq hderiv h5
  have hdm := Nat.div_add_mod M 25
  rw [h25] at hdm
  have hdm9 := Nat.div_add_mod (M / 25) 9
  have h1 : M = 25 * (M / 25) + 5 := by omega
  have h2 : (M / 25) % 9 = 4 := by
    have : M % 9 = (25 * (M / 25) + 5) % 9 := by rw [← h1]
    rw [this] at h9
    omega
  have h3' := Nat.div_add_mod (M / 25) 9
  have h4 : M = 225 * ((M / 25) / 9) + 105 := by omega
  rw [h4]
  simp [Nat.add_mod, Nat.mul_mod]
-- simp.AI include end: giuga_branch_three_five_dvd_mod_225

-- simp.AI include begin: crt_mod_225_49 sha256=f222a32a1ac7b7c64173a5825b29fc2faeb5ee24b20f23cc92ed1974f8caa03c
theorem crt_mod_225_49 (M : ℕ) (h225 : M % 225 = 105) (h49 : M % 49 = 21) : M % 11025 = 3255 := by
  omega
-- simp.AI include end: crt_mod_225_49

theorem giuga_branch_three_five_seven_dvd_mod_11025 (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) :
    M % 11025 = 3255 := by
  have h225 : M % 225 = 105 :=
    giuga_branch_three_five_dvd_mod_225 M hsq hM hderiv h3 h5
  have h49' : M % 49 = 7 * (7 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 7 hM hsq hderiv h7 (by norm_num)
  have h49 : M % 49 = 21 := by omega
  exact crt_mod_225_49 M h225 h49
-- simp.AI include end: giuga_branch_three_five_seven_dvd_mod_11025

-- simp.AI include begin: crt_mod_11025_121 sha256=fffafdba1267923a5a72c6e523bbec97fbc4a9e40f8d4112c0f81bf92f333b0f
theorem crt_mod_11025_121 (M : ℕ) (h11025 : M % 11025 = 3255) (h121 : M % 121 = 77) : M % 1334025 = 168630 := by
  omega
-- simp.AI include end: crt_mod_11025_121
theorem giuga_branch_three_five_seven_eleven_dvd_mod (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors) :
    M % 1334025 = 168630 := by
  have h11025 : M % 11025 = 3255 :=
    giuga_branch_three_five_seven_dvd_mod_11025 M hsq hM hderiv h3 h5 h7
  have h121 : M % 121 = 77 := by
    have h := giuga_branch_prime_dvd_forces_mod_sq M 11 hM hsq hderiv h11 (by norm_num)
    norm_num at h
    exact h
  exact crt_mod_11025_121 M h11025 h121
-- simp.AI include end: giuga_branch_three_five_seven_eleven_dvd_mod

-- simp.AI include begin: giuga_branch_three_five_seven_eleven_odd_mod sha256=adba6b353169ece6f59ebfdadd0f761e2865074fd51273b87778f79010d8c6ae
theorem giuga_branch_three_five_seven_eleven_odd_mod (M : ℕ) (hmod : M % 1334025 = 168630)
    (hodd : Odd M) : M % 2668050 = 1502655 := by
  have hM2 : M % 2 = 1 := Nat.odd_iff.mp hodd
  have hpair : Nat.ModEq 1334025 M 1502655 ∧ Nat.ModEq 2 M 1502655 := ⟨hmod, hM2⟩
  have hcop : Nat.Coprime 1334025 2 := by norm_num
  have hfin : Nat.ModEq (1334025 * 2) M 1502655 :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp hpair
  exact hfin
-- simp.AI include end: giuga_branch_three_five_seven_eleven_odd_mod

theorem giuga_branch_three_five_seven_eleven_thirteen_dvd_mod
    (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) :
    M % 450900450 = 166921755 := by
  have h133 := giuga_branch_three_five_seven_eleven_dvd_mod M hsq hM hderiv h3 h5 h7 h11
  have hoddmod : M % 2668050 = 1502655 :=
    giuga_branch_three_five_seven_eleven_odd_mod M h133 hodd
  have h13sq := giuga_branch_prime_dvd_forces_mod_sq M 13 hM hsq hderiv h13 (by norm_num)
  have h169 : M % 169 = 117 := by
    simpa using h13sq
  have hc : Nat.Coprime 2668050 169 := by decide
  have e1 : (166921755 : ℕ) % 2668050 = 1502655 := by norm_num
  have e2 : (166921755 : ℕ) % 169 = 117 := by norm_num
  have h1 : M % 2668050 = 166921755 % 2668050 := by rw [hoddmod, e1]
  have h2 : M % 169 = 166921755 % 169 := by rw [h169, e2]
  have hm := crt_modEq_mul_of_coprime M 166921755 2668050 169 hc h1 h2
  have hnum : 2668050 * 169 = 450900450 := by norm_num
  rw [hm, hnum]
-- simp.AI include end: giuga_branch_three_five_seven_eleven_thirteen_dvd_mod

theorem giuga_branch_seventeen_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors) :
    M % 130310230050 = 52922274405 := by
  have hA : M % 450900450 = 166921755 :=
    giuga_branch_three_five_seven_eleven_thirteen_dvd_mod M hsq hM hodd hderiv h3 h5 h7 h11 h13
  have hB2 : M % 289 = 221 := by
    have h := giuga_branch_prime_dvd_forces_mod_sq M 17 hM hsq hderiv h17 (by norm_num)
    norm_num at h
    exact h
  have hcop : Nat.Coprime 450900450 289 := by decide
  have e1 : (52922274405 : ℕ) % 450900450 = 166921755 := by norm_num
  have e2 : (52922274405 : ℕ) % 289 = 221 := by norm_num
  have h1 : M % 450900450 = 52922274405 % 450900450 := by rw [hA, e1]
  have h2 : M % 289 = 52922274405 % 289 := by rw [hB2, e2]
  have hc := crt_modEq_mul_of_coprime M 52922274405 450900450 289 hcop h1 h2
  have hmul : (450900450 : ℕ) * 289 = 130310230050 := by norm_num
  have e3 : (52922274405 : ℕ) % 130310230050 = 52922274405 := by norm_num
  rw [hmul] at hc
  rw [e3] at hc
  exact hc
-- simp.AI include end: giuga_branch_seventeen_stratum

-- simp.AI include begin: giuga_branch_mod_eight_card_relation sha256=45d07eddc10197cc107b4fd716e29f058f5acfbb8563d6b7539774c756bb5183
-- proof source rebuilt in dependency order

-- simp.AI include begin: giuga_branch_mod_four_pinned sha256=3f6d75f5dace47c40994f137918c745dfd4c2defcc610e93ce09e0bfb611e255
lemma prod_mod_four_odd_finset (s : Finset ℕ) (h : ∀ p ∈ s, p % 2 = 1) :
    (∏ p ∈ s, p) % 4 = (3 ^ (s.filter (fun p => p % 4 = 3)).card) % 4 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ p ∈ s, p % 2 = 1 := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have ha2 : a % 2 = 1 := h a (Finset.mem_insert_self a s)
    have h4 : a % 4 = 1 ∨ a % 4 = 3 := by
      have hlt : a % 4 < 4 := Nat.mod_lt a (by norm_num)
      have hpar : a % 4 % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 4)]
        exact ha2
      omega
    have hres := ih hs
    rw [Finset.prod_insert ha, Nat.mul_mod, hres, Finset.filter_insert]
    rcases h4 with h1 | h3
    · rw [if_neg (by omega : ¬ (a % 4 = 3)), h1]
      simp [Nat.mod_mod]
    · rw [if_pos h3]
      rw [Finset.card_insert_of_notMem]
      · rw [h3, pow_succ']
        simp [Nat.mul_mod]
      · simp only [Finset.mem_filter, not_and]
        intro hmem _
        exact ha hmem

lemma three_pow_mod_four_parity :
    ∀ a : ℕ, (a % 2 = 0 → 3 ^ a % 4 = 1) ∧ (a % 2 = 1 → 3 ^ a % 4 = 3) := by
  intro a
  induction a with
  | zero =>
    constructor
    · intro _; norm_num
    · intro h; omega
  | succ a ih =>
    constructor
    · intro h
      have h1 : a % 2 = 1 := by omega
      have hh := ih.2 h1
      rw [pow_succ', Nat.mul_mod, hh]
    · intro h
      have h0 : a % 2 = 0 := by omega
      have hh := ih.1 h0
      rw [pow_succ', Nat.mul_mod, hh]

-- simp.AI include begin: giuga_branch_class_parity_dichotomy sha256=06530d0bf519c06301cf0430ce7517eea1408d035ab0db00e588ad6f03e93d54
-- simp.AI include begin: giuga_sum_primes_mod_eight sha256=f09ccc2cb8e76de059412478df5dc037afa3350fdcf0e6190239ee4ebbf8e075
-- Giuga branch prime sum modulo 8

-- simp.AI include begin: odd_deriv_mod8 sha256=fa3d6fcf73b758903eb5c54b6ef5ce76eba12d32ea319bfd6ac5e147e1eefd06
theorem odd_deriv_mod8 (N : ℕ) (hN : Odd N) :
    Nat.ModEq 8 (∑ q ∈ N.primeFactors, N / q) (N * ∑ q ∈ N.primeFactors, q) := by
  have hterm : ∀ q ∈ N.primeFactors, Nat.ModEq 8 (N / q) (N * q) := by
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hqOdd : Odd q := by
      have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
      exact (Nat.odd_mul.mp hoddmul).1
    have hq8 : q ^ 2 % 8 = 1 := by
      rcases hqOdd with ⟨k, hk⟩
      rw [hk]
      have hk2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      rw [hk2]
      rcases Nat.even_mul_succ_self k with ⟨t, ht⟩
      rw [ht]
      omega
    have hq8mod : Nat.ModEq 8 (q ^ 2) 1 := by
      show q ^ 2 % 8 = 1 % 8
      rw [hq8]
    have h1 : q ^ 2 * (N / q) = N * q := by
      calc
        q ^ 2 * (N / q) = (q * (N / q)) * q := by ring
        _ = N * q := by rw [hmul]
    have hstep : Nat.ModEq 8 (N / q) (q ^ 2 * (N / q)) := by
      have hm := Nat.ModEq.mul_right (N / q) hq8mod
      simpa using hm.symm
    simpa [h1] using hstep
  have hsum := Nat.ModEq.sum hterm
  have hfactor : (∑ q ∈ N.primeFactors, N * q) = N * ∑ q ∈ N.primeFactors, q := by
    rw [Finset.mul_sum]
  simpa [hfactor] using hsum
-- simp.AI include end: odd_deriv_mod8
theorem giuga_sum_primes_mod_eight (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∑ q ∈ M.primeFactors, q) % 8 = 6 := by
  set S := ∑ q ∈ M.primeFactors, q
  have hMS : Nat.ModEq 8 (2 * M - 4) (M * S) := by
    have h0 := odd_deriv_mod8 M hodd
    rw [h] at h0
    simpa [S] using h0
  have oddSq8 : ∀ q : ℕ, Odd q → q ^ 2 % 8 = 1 := by
    intro q hq
    rcases hq with ⟨k, hk⟩
    rw [hk]
    have hk2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [hk2]
    rcases Nat.even_mul_succ_self k with ⟨t, ht⟩
    rw [ht]
    omega
  have hsqM : Nat.ModEq 8 (M * M) 1 := by
    have h2 : M ^ 2 % 8 = 1 := oddSq8 M hodd
    have heq : M * M = M ^ 2 := by ring
    show (M * M) % 8 = 1 % 8
    rw [heq, h2]
  have hA : Nat.ModEq 8 (M * (M * S)) S := by
    have h0 := hsqM.mul (Nat.ModEq.refl S)
    have h0' : Nat.ModEq 8 ((M * M) * S) S := by simpa using h0
    have heq : M * (M * S) = (M * M) * S := by ring
    rw [heq]
    exact h0'
  have hB : Nat.ModEq 8 (M * (2 * M - 4)) 6 := by
    have hm_eq : (M * (2 * M - 4)) % 8 = 6 := by
      have hlt : M % 8 < 8 := Nat.mod_lt M (by norm_num)
      have hpar : M % 2 = 1 := Nat.odd_iff.mp hodd
      have hM8 : M % 8 = 1 ∨ M % 8 = 3 ∨ M % 8 = 5 ∨ M % 8 = 7 := by omega
      rw [Nat.mul_mod]
      rcases hM8 with h8 | h8 | h8 | h8
      · have h2 : (2 * M - 4) % 8 = 6 := by omega
        rw [h8, h2]
      · have h2 : (2 * M - 4) % 8 = 2 := by omega
        rw [h8, h2]
      · have h2 : (2 * M - 4) % 8 = 6 := by omega
        rw [h8, h2]
      · have h2 : (2 * M - 4) % 8 = 2 := by omega
        rw [h8, h2]
    show (M * (2 * M - 4)) % 8 = 6 % 8
    rw [hm_eq]
  have hmult := (Nat.ModEq.refl M).mul hMS
  have h1 : Nat.ModEq 8 (M * (2 * M - 4)) (M * (M * S)) := hmult
  have h2 : Nat.ModEq 8 (M * (2 * M - 4)) S := h1.trans hA
  have h3 : Nat.ModEq 8 S 6 := h2.symm.trans hB
  simpa [S, Nat.ModEq] using h3
-- simp.AI include end: giuga_sum_primes_mod_eight

-- simp.AI include begin: sum_mod_four_of_odd_finset sha256=57502750f421f03f2de8ad2b47b3165c22b61d92227d2df3d812a0dda6e91d44
theorem sum_mod_four_of_odd_finset (S : Finset ℕ) (hS : ∀ q ∈ S, q % 2 = 1) :
    (∑ q ∈ S, q) % 4 = (S.card + 2 * (S.filter (fun q => q % 4 = 3)).card) % 4 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha1 : a % 2 = 1 := hS a (Finset.mem_insert_self a s)
      have hs : ∀ q ∈ s, q % 2 = 1 := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have ihn := ih hs
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hcard : ((insert a s).filter (fun q => q % 4 = 3)).card
          = (if a % 4 = 3 then 1 else 0) + (s.filter (fun q => q % 4 = 3)).card := by
        rw [Finset.filter_insert]
        split_ifs with h3
        · rw [Finset.card_insert_of_notMem]
          · omega
          · simp [ha]
        · simp
      rw [hcard]
      have hd := Nat.div_add_mod a 4
      have hd2 := Nat.div_add_mod (∑ q ∈ s, q) 4
      by_cases h3 : a % 4 = 3
      · simp only [h3, if_true]
        omega
      · have ha4 : a % 4 = 1 := by omega
        simp only [h3, if_false]
        omega
-- simp.AI include end: sum_mod_four_of_odd_finset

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

theorem giuga_branch_class_parity_dichotomy (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (M.primeFactors.card % 4 = 0 ∧ Odd (M.primeFactors.filter (fun p => p % 4 = 3)).card) ∨
    (M.primeFactors.card % 4 = 2 ∧ Even (M.primeFactors.filter (fun p => p % 4 = 3)).card) := by
  have hodd2 : ∀ q ∈ M.primeFactors, q % 2 = 1 := by
    intro q hq
    have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq
    rcases hqp.eq_two_or_odd with h2 | ho
    · subst h2
      exfalso
      obtain ⟨k, hk⟩ := hqM
      obtain ⟨t, ht⟩ := hodd
      omega
    · exact ho
  have h8 : (∑ q ∈ M.primeFactors, q) % 8 = 6 := giuga_sum_primes_mod_eight M hM hodd h
  have h4 : (∑ q ∈ M.primeFactors, q) % 4 = 2 := by omega
  have hclass := sum_mod_four_of_odd_finset M.primeFactors hodd2
  have hmain : (M.primeFactors.card + 2 * (M.primeFactors.filter (fun p => p % 4 = 3)).card) % 4 = 2 := by
    rw [hclass] at h4
    exact h4
  have heven : Even M.primeFactors.card := giuga_branch_card_even M hM hodd hsq h
  have hc2 : M.primeFactors.card % 2 = 0 := Nat.even_iff.mp heven
  set a := (M.primeFactors.filter (fun p => p % 4 = 3)).card with ha
  have hlt : M.primeFactors.card % 4 < 4 := Nat.mod_lt _ (show 0 < 4 by norm_num)
  have hmod2 : a % 2 = 0 ∨ a % 2 = 1 := by
    have := Nat.mod_lt a (show 0 < 2 by norm_num)
    omega
  rcases hmod2 with h0 | h1
  · have h3 : 2 * a % 4 = 0 := by
      obtain ⟨k, hk⟩ := (Nat.dvd_iff_mod_eq_zero).mpr h0
      rw [hk]; omega
    have hcard : M.primeFactors.card % 4 = 2 := by
      rw [Nat.add_mod, h3] at hmain
      omega
    right
    refine ⟨hcard, ?_⟩
    exact Nat.even_iff.mpr h0
  · have h3 : 2 * a % 4 = 2 := by
      have hdiv := Nat.div_add_mod a 2
      have hk : a = 2 * (a / 2) + 1 := by omega
      rw [hk]; omega
    have hcard : M.primeFactors.card % 4 = 0 := by
      rw [Nat.add_mod, h3] at hmain
      omega
    left
    refine ⟨hcard, ?_⟩
    exact Nat.odd_iff.mpr h1
-- simp.AI include end: giuga_branch_class_parity_dichotomy

theorem giuga_branch_mod_four_pinned (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (M.primeFactors.card % 4 = 0 → M % 4 = 3) ∧ (M.primeFactors.card % 4 = 2 → M % 4 = 1) := by
  classical
  have hs : ∀ p ∈ M.primeFactors, p % 2 = 1 := by
    intro p hp
    exact Nat.odd_iff.mp (Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp))
  have hprod4 := prod_mod_four_odd_finset M.primeFactors hs
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hprod4
  have h3 := three_pow_mod_four_parity (M.primeFactors.filter (fun p => p % 4 = 3)).card
  rcases giuga_branch_class_parity_dichotomy M hM hodd hsq h with ⟨hc0, haodd⟩ | ⟨hc2, haeven⟩
  · constructor
    · intro _
      rw [hprod4]
      exact h3.2 (Nat.odd_iff.mp haodd)
    · intro hc
      rw [hc0] at hc
      exact absurd hc (by norm_num)
  · constructor
    · intro hc
      rw [hc2] at hc
      exact absurd hc (by norm_num)
    · intro _
      rw [hprod4]
      exact h3.1 (Nat.even_iff.mp haeven)
-- simp.AI include end: giuga_branch_mod_four_pinned

-- simp.AI include begin: giuga_branch_class_count_mod_four sha256=28781c0f021407557653e922ecdce8f19e4817bb00068314ffc37b7a110caab7
-- simp.AI include begin: giuga_branch_product_eq_neg_one_pow_card sha256=bf88acce6d48c16186ed33442ddca7c5c1e4afffc97250d1de294f2a127ed27f
-- global product via chi4

-- simp.AI include begin: giuga_branch_jacobi_cofactor_eq_neg_one sha256=76e072e0a491234a1b90164b7c2588def01aeb6342830d710d95ae52ef767ce3
-- local quadratic-residue identity on a Giuga branch

-- simp.AI include begin: dvd_div_add_four_of_deriv_eq_two_mul_sub_four sha256=185f53dfa856e36891b512ad466b9732eb00a9e9f0d6178feb9a6fdc0146d5b4
-- assembly: include the congruence lemma first

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
theorem giuga_branch_jacobi_cofactor_eq_neg_one
    (M p : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hp : p ∈ M.primeFactors)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    jacobiSym ((M / p : ℕ) : ℤ) p = jacobiSym (-1 : ℤ) p := by
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hpdivM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hpnot : ¬ p ∣ M / p := by
    intro hpc
    have hpmul : M = p * (M / p) := (Nat.mul_div_cancel' hpdivM).symm
    rcases hpc with ⟨k, hk⟩
    have hp2dvd : p * p ∣ M := by
      refine ⟨k, ?_⟩
      rw [hpmul, hk]
      ring
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp_prime hp2dvd
  have hdvd : p ∣ M / p + 4 :=
    dvd_div_add_four_of_deriv_eq_two_mul_sub_four M p hsq hp hM h
  let c : ℕ := M / p
  let a : ℤ := -(c : ℤ)
  have hcast : ((c + 4 : ℕ) : ZMod p) = 0 := by
    exact (ZMod.natCast_eq_zero_iff _ _).2 (by simpa [c] using hdvd)
  have hzero : (c : ZMod p) + 4 = 0 := by
    simpa using hcast
  have hgoal : (2 : ZMod p) ^ 2 - (a : ZMod p) * (1 : ZMod p) ^ 2 = 0 := by
    have heq : (2 : ZMod p) ^ 2 - (a : ZMod p) * (1 : ZMod p) ^ 2
        = (c : ZMod p) + 4 := by
      dsimp [a]
      push_cast
      ring
    rw [heq]
    exact hzero
  have han : (a : ZMod p) ≠ 0 := by
    intro haz
    have hneg : (a : ZMod p) = -((c : ℕ) : ZMod p) := by
      dsimp [a]
      push_cast
      ring
    have hc0 : ((c : ℕ) : ZMod p) = 0 := by
      rw [hneg] at haz
      exact neg_eq_zero.mp haz
    have hpc : p ∣ c := (ZMod.natCast_eq_zero_iff _ _).1 hc0
    exact hpnot (by simpa [c] using hpc)
  have hlegendre_negc : legendreSym p a = 1 := by
    refine legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero (p := p) (a := a) han ?_ hgoal
    exact one_ne_zero
  have hmul_neg : legendreSym p (-1 : ℤ) * legendreSym p (c : ℤ) = 1 := by
    have haeq : (-1 : ℤ) * (c : ℤ) = a := by
      dsimp [a]
      ring
    rw [← legendreSym.mul, haeq]
    exact hlegendre_negc
  have hlegendre : legendreSym p (c : ℤ) = legendreSym p (-1 : ℤ) := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul_neg with ⟨hL, hM⟩ | ⟨hL, hM⟩
    · rw [hL, hM]
    · rw [hL, hM]
  calc
    jacobiSym ((M / p : ℕ) : ℤ) p = legendreSym p ((M / p : ℕ) : ℤ) := by
      exact (jacobiSym.legendreSym.to_jacobiSym p ((M / p : ℕ) : ℤ)).symm
    _ = legendreSym p (c : ℤ) := by rfl
    _ = legendreSym p (-1 : ℤ) := hlegendre
    _ = jacobiSym (-1 : ℤ) p := by
      exact (jacobiSym.legendreSym.to_jacobiSym p (-1 : ℤ))
-- simp.AI include end: giuga_branch_jacobi_cofactor_eq_neg_one

theorem jacobiSym_neg_one_prime (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    jacobiSym (-1 : ℤ) p = if p % 4 = 3 then (-1 : ℤ) else 1 := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hpmod2 : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with h2 | hoddp
    · exact absurd h2 hp2
    · exact hoddp
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have hmod : (p % 4) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 4)]
      exact hpmod2
    have hlt : p % 4 < 4 := Nat.mod_lt p (by norm_num)
    interval_cases h : p % 4 <;> simp_all
  rw [← jacobiSym.legendreSym.to_jacobiSym p (-1 : ℤ)]
  rw [legendreSym.at_neg_one hp2]
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  rcases hp4 with h1 | h3
  · simp [hpmod2, h1]
  · simp [hpmod2, h3]

theorem giuga_branch_product_eq_neg_one_pow_card
    (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∏ p ∈ M.primeFactors, jacobiSym ((M / p : ℕ) : ℤ) p)
      = (-1 : ℤ) ^ (M.primeFactors.filter (fun p => p % 4 = 3)).card := by
  classical
  have hprime : ∀ p ∈ M.primeFactors, Nat.Prime p := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  have hpnot2 : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hp2
    have h2mem : 2 ∈ M.primeFactors := by simpa [hp2] using hp
    have h2dvd : 2 ∣ M := Nat.dvd_of_mem_primeFactors h2mem
    rcases h2dvd with ⟨k, hk⟩
    rcases hodd with ⟨r, hr⟩
    omega
  have hfact : ∀ p ∈ M.primeFactors,
      jacobiSym ((M / p : ℕ) : ℤ) p =
        (if p % 4 = 3 then (-1 : ℤ) else 1) := by
    intro p hp
    rw [giuga_branch_jacobi_cofactor_eq_neg_one M p hM hodd hsq hp h]
    exact jacobiSym_neg_one_prime p (hprime p hp) (hpnot2 p hp)
  calc
    (∏ p ∈ M.primeFactors, jacobiSym ((M / p : ℕ) : ℤ) p)
        = ∏ p ∈ M.primeFactors, (if p % 4 = 3 then (-1 : ℤ) else 1) := by
            exact Finset.prod_congr rfl (fun p hp => hfact p hp)
    _ = (-1 : ℤ) ^ (M.primeFactors.filter (fun p => p % 4 = 3)).card := by
            rw [Finset.prod_ite (p := fun p => p % 4 = 3)
                 (f := fun _ => (-1 : ℤ)) (g := fun _ => (1 : ℤ))]
            simp [Finset.prod_const]
-- simp.AI include end: giuga_branch_product_eq_neg_one_pow_card

-- simp.AI include begin: giuga_branch_product_eq_choose_sign sha256=417757d8441b747b0c7531b010af07892ad9e299619441c1d1134d5606341326
-- product equals reciprocity sign

-- simp.AI include begin: global_product_expand_ordered sha256=58c99324d1b889c133784b33033694c45ec0dbaf309dff5914868ea5c2cddeb4
-- simp.AI include begin: prod_erase_primeFactors_eq_div sha256=414f83b9dd30a7bbbe4e58c02f90dd544dd2f9436c34206a135b43376bcd6618
-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_erase_primeFactors_eq_div
    (m p : ℕ) (hsq : Squarefree m) (hp : p ∈ m.primeFactors) :
    (∏ q ∈ m.primeFactors.erase p, q) = m / p := by
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_pos : 0 < p := hp_prime.pos
  have hmul : p * (∏ q ∈ m.primeFactors.erase p, q) = m := by
    calc
      p * (∏ q ∈ m.primeFactors.erase p, q)
          = (∏ x ∈ m.primeFactors, x) :=
              Finset.mul_prod_erase m.primeFactors (fun x : ℕ => x) hp
      _ = m := (prod_primeFactors_squarefree m hsq).symm
  calc
    (∏ q ∈ m.primeFactors.erase p, q)
        = (p * (∏ q ∈ m.primeFactors.erase p, q)) / p := by
            exact (Nat.mul_div_cancel_left (∏ q ∈ m.primeFactors.erase p, q) hp_pos).symm
    _ = m / p := by rw [hmul]
-- simp.AI include end: prod_erase_primeFactors_eq_div

-- simp.AI include begin: jacobiSym_finset_prod_left sha256=771b616544538e30cec8bd336a09ae55a37047ff22584640c455428a10df9cc7
theorem jacobiSym_finset_prod_left (s : Finset ℕ) (b : ℕ) :
    jacobiSym (∏ n ∈ s, (n : ℤ)) b = ∏ n ∈ s, jacobiSym (n : ℤ) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert n t hn ih =>
      rw [Finset.prod_insert hn, Finset.prod_insert hn]
      rw [jacobiSym.mul_left]
      rw [ih]
-- simp.AI include end: jacobiSym_finset_prod_left

theorem global_product_expand_ordered (m : ℕ) (hsq : Squarefree m) :
    (∏ p ∈ m.primeFactors, jacobiSym ((m / p : ℕ) : ℤ) p)
      = ∏ p ∈ m.primeFactors, ∏ q ∈ m.primeFactors.erase p, jacobiSym (q : ℤ) p := by
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hcof : ((m / p : ℕ) : ℤ) = ∏ q ∈ m.primeFactors.erase p, (q : ℤ) := by
    rw [← prod_erase_primeFactors_eq_div m p hsq hp]
    push_cast
    rfl
  rw [hcof]
  exact jacobiSym_finset_prod_left (m.primeFactors.erase p) p
-- simp.AI include end: global_product_expand_ordered

-- simp.AI include begin: ordered_pair_jacobi_product_eq_sign sha256=d3e7ececa5ef130394a4e53f387ed776520c44b92b4492796baad7e10112255e
-- simp.AI include begin: ordered_pair_product_insert_decomp sha256=9af8b71a5c8796498698b35d91cf1f367aa05a95ae69a6dafa018f20605680f3
theorem ordered_pair_product_insert_decomp
    (a : ℕ) (t : Finset ℕ) (ha : a ∉ t) (F : ℕ → ℕ → ℤ) :
    (∏ p ∈ insert a t, ∏ q ∈ (insert a t).erase p, F q p)
      = (∏ q ∈ t, F q a) * (∏ p ∈ t, F a p) * (∏ p ∈ t, ∏ q ∈ t.erase p, F q p) := by
  classical
  have hinner :
      (∏ p ∈ t, ∏ q ∈ (insert a t).erase p, F q p)
        = (∏ p ∈ t, F a p) * (∏ p ∈ t, ∏ q ∈ t.erase p, F q p) := by
    calc
      (∏ p ∈ t, ∏ q ∈ (insert a t).erase p, F q p)
          = (∏ p ∈ t, ∏ q ∈ insert a (t.erase p), F q p) := by
              refine Finset.prod_congr rfl ?_
              intro p hp
              have hpa : a ≠ p := by
                intro h
                exact ha (by rw [h]; exact hp)
              rw [Finset.erase_insert_of_ne hpa]
      _ = (∏ p ∈ t, F a p * ∏ q ∈ t.erase p, F q p) := by
              refine Finset.prod_congr rfl ?_
              intro p hp
              have ha_erase : a ∉ t.erase p := by
                intro hmem
                exact ha (Finset.mem_of_mem_erase hmem)
              rw [Finset.prod_insert ha_erase]
      _ = (∏ p ∈ t, F a p) * (∏ p ∈ t, ∏ q ∈ t.erase p, F q p) := by
              rw [Finset.prod_mul_distrib]
  calc
    (∏ p ∈ insert a t, ∏ q ∈ (insert a t).erase p, F q p)
        = (∏ q ∈ t, F q a) * (∏ p ∈ t, ∏ q ∈ (insert a t).erase p, F q p) := by
            rw [Finset.prod_insert ha]
            rw [Finset.erase_insert ha]
    _ = (∏ q ∈ t, F q a) * ((∏ p ∈ t, F a p) * (∏ p ∈ t, ∏ q ∈ t.erase p, F q p)) := by
            rw [hinner]
    _ = (∏ q ∈ t, F q a) * (∏ p ∈ t, F a p) * (∏ p ∈ t, ∏ q ∈ t.erase p, F q p) := by
            rw [mul_assoc]
-- simp.AI include end: ordered_pair_product_insert_decomp

-- simp.AI include begin: jacobiSym_pair_factor_indicator sha256=960773162fd74370d3f4d2a2c3bce928b32f41e158ec9d4c9a01f25ad5b49a9b
-- simp.AI include begin: jacobiSym_pair_reciprocity sha256=1c84dbc2f4c775b496b5ee9fc5417954ae517620c765929c04b359e0ffc8b076
theorem jacobiSym_pair_reciprocity
    (p a : ℕ) (hp : Nat.Prime p) (ha : Nat.Prime a)
    (hpa : p ≠ 2) (ha2 : a ≠ 2) (hne : p ≠ a) :
    jacobiSym (p : ℤ) a * jacobiSym (a : ℤ) p
      = (-1 : ℤ) ^ (p / 2 * (a / 2)) := by
  haveI hpF : Fact (Nat.Prime p) := ⟨hp⟩
  haveI haF : Fact (Nat.Prime a) := ⟨ha⟩
  have hrec : legendreSym a (p : ℤ) * legendreSym p (a : ℤ)
      = (-1 : ℤ) ^ (p / 2 * (a / 2)) :=
    legendreSym.quadratic_reciprocity (p := p) (q := a) hpa ha2 hne
  have h1 : legendreSym a (p : ℤ) = jacobiSym (p : ℤ) a :=
    jacobiSym.legendreSym.to_jacobiSym a (p : ℤ)
  have h2 : legendreSym p (a : ℤ) = jacobiSym (a : ℤ) p :=
    jacobiSym.legendreSym.to_jacobiSym p (a : ℤ)
  rw [h1, h2] at hrec
  exact hrec
-- simp.AI include end: jacobiSym_pair_reciprocity

-- simp.AI include begin: neg_one_pow_half_mul_half sha256=08cc6e91afefbe622683909c15a4b45925c8ff65951c1707e2b471a584b768b2
theorem neg_one_pow_half_mul_half
    (p a : ℕ) (hp : p % 4 = 1 ∨ p % 4 = 3)
    (ha : a % 4 = 1 ∨ a % 4 = 3) :
    (-1 : ℤ) ^ (p / 2 * (a / 2)) =
      if p % 4 = 3 ∧ a % 4 = 3 then (-1 : ℤ) else 1 := by
  rcases hp with hp | hp <;> rcases ha with ha | ha
  · have hp2 : p / 2 = 2 * (p / 4) := by omega
    have ha2 : a / 2 = 2 * (a / 4) := by omega
    have he : Even (p / 2 * (a / 2)) := by
      refine ⟨2 * (p / 4) * (a / 4), ?_⟩
      rw [hp2, ha2]
      ring
    rw [he.neg_one_pow]
    simp [hp, ha]
  · have hp2 : p / 2 = 2 * (p / 4) := by omega
    have ha2 : a / 2 = 2 * (a / 4) + 1 := by omega
    have he : Even (p / 2 * (a / 2)) := by
      refine ⟨(p / 4) * (2 * (a / 4) + 1), ?_⟩
      rw [hp2, ha2]
      ring
    rw [he.neg_one_pow]
    simp [hp, ha]
  · have hp2 : p / 2 = 2 * (p / 4) + 1 := by omega
    have ha2 : a / 2 = 2 * (a / 4) := by omega
    have he : Even (p / 2 * (a / 2)) := by
      refine ⟨(2 * (p / 4) + 1) * (a / 4), ?_⟩
      rw [hp2, ha2]
      ring
    rw [he.neg_one_pow]
    simp [hp, ha]
  · have hp2 : p / 2 = 2 * (p / 4) + 1 := by omega
    have ha2 : a / 2 = 2 * (a / 4) + 1 := by omega
    have ho : Odd (p / 2 * (a / 2)) := by
      refine ⟨2 * (p / 4) * (a / 4) + (p / 4) + (a / 4), ?_⟩
      rw [hp2, ha2]
      ring
    rw [ho.neg_one_pow]
    simp [hp, ha]
-- simp.AI include end: neg_one_pow_half_mul_half

theorem jacobiSym_pair_factor_indicator
    (p a : ℕ) (hp : Nat.Prime p) (ha : Nat.Prime a)
    (hpa : p ≠ 2) (ha2 : a ≠ 2) (hne : p ≠ a) :
    jacobiSym (p : ℤ) a * jacobiSym (a : ℤ) p
      = if p % 4 = 3 ∧ a % 4 = 3 then (-1 : ℤ) else 1 := by
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have hodd : p % 2 = 1 := (hp.mod_two_eq_one_iff_ne_two).2 hpa
    exact Nat.odd_mod_four_iff.mp hodd
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by
    have hodd : a % 2 = 1 := (ha.mod_two_eq_one_iff_ne_two).2 ha2
    exact Nat.odd_mod_four_iff.mp hodd
  rw [jacobiSym_pair_reciprocity p a hp ha hpa ha2 hne]
  exact neg_one_pow_half_mul_half p a hp4 ha4
-- simp.AI include end: jacobiSym_pair_factor_indicator

theorem ordered_pair_jacobi_product_eq_sign
    (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hodd : ∀ p ∈ S, p ≠ 2) :
    (∏ p ∈ S, ∏ q ∈ S.erase p, jacobiSym (q : ℤ) p)
      = (-1 : ℤ) ^ Nat.choose ((S.filter (fun p => p % 4 = 3)).card) 2 := by
  classical
  revert hprime hodd
  induction S using Finset.induction_on with
  | empty =>
      intro hprime hodd
      simp
  | insert a t ha ih =>
      intro hprime hodd
      have ha_prime : Nat.Prime a := hprime a (Finset.mem_insert_self a t)
      have ha_odd : a ≠ 2 := hodd a (Finset.mem_insert_self a t)
      have ht_prime : ∀ p ∈ t, Nat.Prime p := fun p hp => hprime p (Finset.mem_insert_of_mem hp)
      have ht_odd : ∀ p ∈ t, p ≠ 2 := fun p hp => hodd p (Finset.mem_insert_of_mem hp)
      have hIH := ih ht_prime ht_odd
      have hpair :
          (∏ p ∈ t, jacobiSym (p : ℤ) a) * (∏ p ∈ t, jacobiSym (a : ℤ) p)
            = (-1 : ℤ) ^ (if a % 4 = 3 then (t.filter (fun p => p % 4 = 3)).card else 0) := by
        have hfactor :
            (∏ p ∈ t, (jacobiSym (p : ℤ) a * jacobiSym (a : ℤ) p))
              = (∏ p ∈ t, (if p % 4 = 3 ∧ a % 4 = 3 then (-1 : ℤ) else 1)) := by
          refine Finset.prod_congr rfl ?_
          intro p hp
          have hp_ne_a : p ≠ a := by
            intro h
            apply ha
            rw [← h]
            exact hp
          exact jacobiSym_pair_factor_indicator p a (ht_prime p hp) ha_prime (ht_odd p hp) ha_odd hp_ne_a
        calc
          (∏ p ∈ t, jacobiSym (p : ℤ) a) * (∏ p ∈ t, jacobiSym (a : ℤ) p)
              = (∏ p ∈ t, (jacobiSym (p : ℤ) a * jacobiSym (a : ℤ) p)) := by
                  rw [Finset.prod_mul_distrib]
          _ = (∏ p ∈ t, (if p % 4 = 3 ∧ a % 4 = 3 then (-1 : ℤ) else 1)) := hfactor
          _ = (-1 : ℤ) ^ (if a % 4 = 3 then (t.filter (fun p => p % 4 = 3)).card else 0) := by
              by_cases ha4 : a % 4 = 3
              · have hprod_filter :
                    (∏ p ∈ t, (if p % 4 = 3 then (-1 : ℤ) else 1))
                      = (-1 : ℤ) ^ (t.filter (fun p => p % 4 = 3)).card := by
                  rw [← Finset.prod_filter]
                  rw [Finset.prod_const]
                simpa [ha4] using hprod_filter
              · simp [ha4]
      rw [ordered_pair_product_insert_decomp a t ha (fun q p => jacobiSym (q : ℤ) p)]
      rw [hpair]
      rw [hIH]
      by_cases ha4 : a % 4 = 3
      · have hcnew : ((insert a t).filter (fun p => p % 4 = 3)).card =
            (t.filter (fun p => p % 4 = 3)).card + 1 := by
          rw [Finset.filter_insert]
          simp [ha4, ha]
        have hchoose :
            Nat.choose ((t.filter (fun p => p % 4 = 3)).card + 1) 2
              = (t.filter (fun p => p % 4 = 3)).card
                + Nat.choose ((t.filter (fun p => p % 4 = 3)).card) 2 := by
          simpa [Nat.choose_one_right] using
            Nat.choose_succ_succ ((t.filter (fun p => p % 4 = 3)).card) 1
        rw [hcnew, if_pos ha4, hchoose]
        rw [← pow_add]
      · have hcnew : ((insert a t).filter (fun p => p % 4 = 3)).card =
            (t.filter (fun p => p % 4 = 3)).card := by
          rw [Finset.filter_insert]
          simp [ha4]
        rw [hcnew, if_neg ha4]
        simp
-- simp.AI include end: ordered_pair_jacobi_product_eq_sign

theorem giuga_branch_product_eq_choose_sign (M : ℕ) (hsq : Squarefree M) (hodd : Odd M) :
    (∏ p ∈ M.primeFactors, jacobiSym ((M / p : ℕ) : ℤ) p)
      = (-1 : ℤ) ^ Nat.choose
          ((M.primeFactors.filter (fun p => p % 4 = 3)).card) 2 := by
  rw [global_product_expand_ordered M hsq]
  apply ordered_pair_jacobi_product_eq_sign
  · intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  · intro p hp hp2
    have h2mem : 2 ∈ M.primeFactors := by simpa [hp2] using hp
    have h2dvd : 2 ∣ M := Nat.dvd_of_mem_primeFactors h2mem
    rcases h2dvd with ⟨k, hk⟩
    rcases hodd with ⟨r, hr⟩
    omega
-- simp.AI include end: giuga_branch_product_eq_choose_sign

-- simp.AI include begin: neg_one_pow_choose_eq_mod_four sha256=61d66eeffc875684a5f6867c7683468ee5ff91761eff7594fbc4fadfa56cc8a0
lemma neg_one_pow_choose_eq_mod_four (c : ℕ)
    (h : (-1 : ℤ) ^ c = (-1 : ℤ) ^ Nat.choose c 2) :
    c % 4 = 0 ∨ c % 4 = 3 := by
  have hne : (-1 : ℤ) ≠ 1 := by norm_num
  have h1 : ((-1 : ℤ) ^ c = 1) ↔ ((-1 : ℤ) ^ Nat.choose c 2 = 1) := by
    rw [h]
  rw [neg_one_pow_eq_one_iff_even hne, neg_one_pow_eq_one_iff_even hne] at h1
  have hpar : c % 2 = (Nat.choose c 2) % 2 := by
    have h0 : (c % 2 = 0) ↔ (Nat.choose c 2 % 2 = 0) := by
      simpa [Nat.even_iff] using h1
    have hc2lt : c % 2 < 2 := Nat.mod_lt c (by norm_num)
    have hk2lt : (Nat.choose c 2) % 2 < 2 := Nat.mod_lt (Nat.choose c 2) (by norm_num)
    interval_cases hc : c % 2 <;> interval_cases hk : (Nat.choose c 2) % 2 <;> simp_all
  have hdecomp : c = 4 * (c / 4) + c % 4 := by
    have := Nat.mod_add_div c 4
    omega
  have hlt4 : c % 4 < 4 := Nat.mod_lt c (by norm_num)
  interval_cases hr : c % 4
  · exact Or.inl rfl
  · have hc : c = 4 * (c / 4) + 1 := by omega
    have hchoose_mod : Nat.choose c 2 % 2 = 0 := by
      let q := c / 4
      have hc' : c = 4 * q + 1 := by simpa [q] using hc
      rw [hc', Nat.choose_two_right]
      have hsub : 4 * q + 1 - 1 = 4 * q := by omega
      rw [hsub]
      have hdiv : 2 ∣ 4 * q := ⟨2 * q, by ring⟩
      rw [Nat.mul_div_assoc (4 * q + 1) hdiv]
      have hhalf : (4 * q) / 2 = 2 * q := by omega
      rw [hhalf]
      have hzero : (2 * q) % 2 = 0 := by omega
      rw [Nat.mul_mod, hzero] <;> norm_num
    have hc_mod2 : c % 2 = 1 := by omega
    omega
  · have hc : c = 4 * (c / 4) + 2 := by omega
    have hchoose_mod : Nat.choose c 2 % 2 = 1 := by
      let q := c / 4
      have hc' : c = 4 * q + 2 := by simpa [q] using hc
      rw [hc', Nat.choose_two_right]
      have hsub : 4 * q + 2 - 1 = 4 * q + 1 := by omega
      rw [hsub]
      have hcomm : (4 * q + 2) * (4 * q + 1) = (4 * q + 1) * (4 * q + 2) := by ring
      rw [hcomm]
      have hdiv : 2 ∣ 4 * q + 2 := ⟨2 * q + 1, by ring⟩
      rw [Nat.mul_div_assoc (4 * q + 1) hdiv]
      have hhalf : (4 * q + 2) / 2 = 2 * q + 1 := by omega
      rw [hhalf]
      have h1mod : (4 * q + 1) % 2 = 1 := by omega
      have h2mod : (2 * q + 1) % 2 = 1 := by omega
      rw [Nat.mul_mod, h1mod, h2mod] <;> norm_num
    have hc_mod2 : c % 2 = 0 := by omega
    omega
  · exact Or.inr rfl
-- simp.AI include end: neg_one_pow_choose_eq_mod_four

theorem giuga_branch_class_count_mod_four (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (hsq : Squarefree M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (M.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 0 ∨
    (M.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 3 := by
  have h1 := giuga_branch_product_eq_neg_one_pow_card M hM hodd hsq h
  have h2 := giuga_branch_product_eq_choose_sign M hsq hodd
  exact neg_one_pow_choose_eq_mod_four (M.primeFactors.filter (fun p => p % 4 = 3)).card (h1.symm.trans h2)
-- simp.AI include end: giuga_branch_class_count_mod_four

-- simp.AI include begin: giuga_sum_primes_mod_eight sha256=f09ccc2cb8e76de059412478df5dc037afa3350fdcf0e6190239ee4ebbf8e075
-- Giuga branch prime sum modulo 8

-- simp.AI include begin: odd_deriv_mod8 sha256=fa3d6fcf73b758903eb5c54b6ef5ce76eba12d32ea319bfd6ac5e147e1eefd06
-- simp.AI include end: giuga_sum_primes_mod_eight

-- simp.AI include begin: giuga_branch_class_parity_dichotomy sha256=06530d0bf519c06301cf0430ce7517eea1408d035ab0db00e588ad6f03e93d54
-- simp.AI include begin: giuga_sum_primes_mod_eight sha256=f09ccc2cb8e76de059412478df5dc037afa3350fdcf0e6190239ee4ebbf8e075
-- Giuga branch prime sum modulo 8

-- simp.AI include begin: odd_deriv_mod8 sha256=fa3d6fcf73b758903eb5c54b6ef5ce76eba12d32ea319bfd6ac5e147e1eefd06
-- simp.AI include end: giuga_branch_class_parity_dichotomy

-- simp.AI include begin: giuga_branch_mod_eight_pinned sha256=2593d51ef55fa584892d16b7b9a6e943f38522138ebf7e3d76d16add511af890
-- simp.AI include begin: giuga_branch_mod_four_pinned sha256=3f6d75f5dace47c40994f137918c745dfd4c2defcc610e93ce09e0bfb611e255
lemma sum_add_pow_modEq_prod_of_mod_eight (A : Finset ℕ) (f : ℕ → ℕ) (c : ℕ) (hc_odd : Odd c) (hc_lt : c < 8) (h8 : ∀ x ∈ A, f x % 8 = c) : Nat.ModEq 16 (∑ x ∈ A, f x + c ^ A.card) (A.card * c + ∏ x ∈ A, f x) := by
  classical
  have hprodZ : (∏ x ∈ A, (f x : ZMod 16)) =
      (c : ZMod 16) ^ A.card + (8 : ZMod 16) * (∑ x ∈ A, ((f x / 8 : ℕ) : ZMod 16)) := by
    revert h8
    induction A using Finset.induction_on with
    | empty =>
        intro h8
        simp
    | insert a s ha ih =>
        intro h8
        have ha8 : f a % 8 = c := h8 a (Finset.mem_insert_self a s)
        have hs8 : ∀ x ∈ s, f x % 8 = c := fun x hx => h8 x (Finset.mem_insert_of_mem hx)
        have ihs := ih hs8
        have hda : f a = c + 8 * (f a / 8) := by
          have hd := Nat.div_add_mod (f a) 8
          rw [ha8] at hd
          omega
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        rw [ihs]
        have hdaZ : (f a : ZMod 16) = (c : ZMod 16) + (8 : ZMod 16) * ((f a / 8 : ℕ) : ZMod 16) := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod 16)) hda
          simpa using hcast
        obtain ⟨t, ht⟩ := (Odd.pow hc_odd : Odd (c ^ s.card))
        obtain ⟨u, hu⟩ := hc_odd
        have hcZ : (c : ZMod 16) = (2 : ZMod 16) * (u : ZMod 16) + 1 := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod 16)) hu
          simpa using hcast
        have hpowZ : (c : ZMod 16) ^ s.card = (2 : ZMod 16) * (t : ZMod 16) + 1 := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod 16)) ht
          simpa using hcast
        rw [hdaZ, pow_succ, hpowZ, hcZ]
        have h16 : (16 : ZMod 16) = 0 := ZMod.natCast_self 16
        have h64 : (64 : ZMod 16) = 0 := by
          have h64eq : (64 : ZMod 16) = (4 : ZMod 16) * (16 : ZMod 16) := by ring
          rw [h64eq, h16, mul_zero]
        ring_nf
        simp [h16, h64]
  have hdecomp : ∀ x ∈ A, f x = c + 8 * (f x / 8) := by
    intro x hx
    have hd := Nat.div_add_mod (f x) 8
    rw [h8 x hx] at hd
    omega
  have hsum : (∑ x ∈ A, f x) = A.card * c + 8 * (∑ x ∈ A, f x / 8) := by
    calc
      (∑ x ∈ A, f x) = ∑ x ∈ A, (c + 8 * (f x / 8)) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hdecomp x hx
      _ = (∑ x ∈ A, c) + (∑ x ∈ A, 8 * (f x / 8)) := by rw [Finset.sum_add_distrib]
      _ = A.card * c + 8 * (∑ x ∈ A, f x / 8) := by
        rw [Finset.sum_const, Finset.mul_sum]
        simp
  have hprodNat : ((∏ x ∈ A, f x : ℕ) : ZMod 16) =
      ((c ^ A.card : ℕ) : ZMod 16) + (8 : ZMod 16) * ((∑ x ∈ A, f x / 8 : ℕ) : ZMod 16) := by
    have hcast : ((∏ x ∈ A, f x : ℕ) : ZMod 16) = ∏ x ∈ A, (f x : ZMod 16) := by
      push_cast
      rfl
    have hsumcast : ((∑ x ∈ A, f x / 8 : ℕ) : ZMod 16) = ∑ x ∈ A, ((f x / 8 : ℕ) : ZMod 16) := by
      push_cast
      rfl
    rw [hcast, hsumcast, Nat.cast_pow]
    exact hprodZ
  have hsumZ : ((∑ x ∈ A, f x : ℕ) : ZMod 16) =
      ((A.card * c : ℕ) : ZMod 16) + (8 : ZMod 16) * ((∑ x ∈ A, f x / 8 : ℕ) : ZMod 16) := by
    rw [hsum]
    push_cast
    ring
  have hmain : (((∑ x ∈ A, f x + c ^ A.card : ℕ) : ZMod 16)) =
      (((A.card * c + ∏ x ∈ A, f x : ℕ) : ZMod 16)) := by
    rw [Nat.cast_add, Nat.cast_add]
    rw [hsumZ, hprodNat]
    push_cast
    ring
  exact (ZMod.natCast_eq_natCast_iff _ _ 16).mp hmain
-- simp.AI include end: sum_add_pow_modEq_prod_of_mod_eight

theorem giuga_branch_sum_prime_squares_mod_sixteen (M : ℕ) (hodd : Odd M) (hsq : Squarefree M) :
    Nat.ModEq 16
      ((∑ p ∈ M.primeFactors, p ^ 2) + 1)
      (M.primeFactors.card + M ^ 2) := by
  have h8 : ∀ x ∈ M.primeFactors, x ^ 2 % 8 = 1 := by
    intro p hp
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hpodd : Odd p := Odd.of_dvd_nat hodd hpdvd
    obtain ⟨k, hk⟩ := Nat.eight_dvd_sq_sub_one_of_odd hpodd
    have hp_pos : 0 < p := by
      obtain ⟨u, hu⟩ := hpodd
      omega
    have hp2_ge : 1 ≤ p ^ 2 := by
      have : 1 ≤ p := hp_pos
      nlinarith [sq_nonneg (p : ℤ)]
    have hp2_eq : p ^ 2 = 8 * k + 1 := by omega
    rw [hp2_eq]
    omega
  have hprod : (∏ p ∈ M.primeFactors, p ^ 2) = M ^ 2 := by
    calc
      (∏ p ∈ M.primeFactors, p ^ 2) = (∏ p ∈ M.primeFactors, p) ^ 2 := by
        rw [Finset.prod_pow]
      _ = M ^ 2 := by rw [← prod_primeFactors_squarefree M hsq]
  have hmod := sum_add_pow_modEq_prod_of_mod_eight M.primeFactors
    (fun p => p ^ 2) 1 (by norm_num) (by norm_num) h8
  simpa [hprod] using hmod
-- simp.AI include end: giuga_branch_sum_prime_squares_mod_sixteen

-- simp.AI include begin: sum_sq_mod_sixteen_filter sha256=1e4476a5ed4532f2dde2ec3e2c4f2a18c3409af882232b2bcf267254d765e90a
lemma odd_sq_mod_sixteen_class (n : ℕ) (hn : Odd n) :
    n ^ 2 % 16 = if n % 8 = 3 ∨ n % 8 = 5 then 9 else 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hk : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  have hdiv := Nat.div_add_mod k 4
  interval_cases h : k % 4
  · have hkq : k = 4 * (k / 4) := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4)) + 1) % 8 = 1 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 1 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 1) + 1) % 8 = 3 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 2 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 2) + 1) % 8 = 5 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 3 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 3) + 1) % 8 = 7 := by omega
    simp [hmod]
    ring_nf
    omega

lemma sum_sq_mod_sixteen_filter (s : Finset ℕ) (hodd : ∀ n ∈ s, Odd n) :
    (∑ n ∈ s, n ^ 2) % 16 =
      (s.card + 8 * (s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5)).card) % 16 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haodd : Odd a := hodd a (by simp)
    have hsodd : ∀ n ∈ s, Odd n := by intro n hn; exact hodd n (by simp [hn])
    have ih' := ih hsodd
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha_sq := odd_sq_mod_sixteen_class a haodd
    have hafilt : a ∉ s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) := by
      intro hmem
      exact ha (Finset.mem_filter.mp hmem).1
    have hfilter : (Finset.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) (insert a s)).card
        = (s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5)).card
          + (if a % 8 = 3 ∨ a % 8 = 5 then 1 else 0) := by
      by_cases hc : a % 8 = 3 ∨ a % 8 = 5
      · have hf : Finset.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) (insert a s)
            = insert a (s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5)) := by
          simp [Finset.filter_insert, hc]
        rw [hf, Finset.card_insert_of_notMem hafilt]
        simp [hc]
      · have hf : Finset.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) (insert a s)
            = s.filter (fun n => n % 8 = 3 ∨ n % 8 = 5) := by
          simp [Finset.filter_insert, hc]
        rw [hf]
        simp [hc]
    rw [hfilter]
    rw [Nat.add_mod, ha_sq, ih']
    by_cases hc : a % 8 = 3 ∨ a % 8 = 5
    · simp [hc]
      omega
    · simp [hc]
      omega
-- simp.AI include end: sum_sq_mod_sixteen_filter

-- simp.AI include begin: even_iff_mod_sixteen_one_of_relation sha256=e5a40592f983d96c78c72a7f96172912c26f076101390b11aa34e2417b78f387
lemma even_iff_mod_sixteen_one_of_relation (r e m : ℕ)
    (h : ((r + 8 * e) % 16 + 1) % 16 = (r + m) % 16) :
    Even e ↔ m % 16 = 1 := by
  by_cases he : Even e
  · constructor
    · intro _
      rcases he with ⟨k, rfl⟩
      simp at h ⊢
      omega
    · intro hm
      exact he
  · have ho : Odd e := Nat.not_even_iff_odd.mp he
    constructor
    · intro hE; contradiction
    · intro hm
      rcases ho with ⟨k, rfl⟩
      simp at h hm
      omega
-- simp.AI include end: even_iff_mod_sixteen_one_of_relation

theorem giuga_branch_square_class_parity (M : ℕ) (hodd : Odd M) (hsq : Squarefree M) :
    Even (M.primeFactors.filter (fun p => p % 8 = 3 ∨ p % 8 = 5)).card ↔ M ^ 2 % 16 = 1 := by
  let S := ∑ p ∈ M.primeFactors, p ^ 2
  let E := (M.primeFactors.filter (fun p => p % 8 = 3 ∨ p % 8 = 5)).card
  have hoddmem : ∀ p ∈ M.primeFactors, Odd p := by
    intro p hp
    have hpodd := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hpne : p ≠ 2 := by
      intro hpeq
      subst p
      obtain ⟨k, hk⟩ := hodd
      omega
    exact hpodd.odd_of_ne_two hpne
  have hSumD := sum_sq_mod_sixteen_filter M.primeFactors hoddmem
  have hSum : S % 16 = (M.primeFactors.card + 8 * E) % 16 := by
    simpa [S, E] using hSumD
  have hSqM := giuga_branch_sum_prime_squares_mod_sixteen M hodd hsq
  have hSqEq : (S + 1) % 16 = (M.primeFactors.card + M ^ 2) % 16 := by
    simpa [Nat.ModEq, S] using hSqM
  have hAdd : ((S % 16) + 1) % 16 = (M.primeFactors.card + M ^ 2) % 16 := by
    simpa [Nat.add_mod] using hSqEq
  rw [hSum] at hAdd
  have hParity : Even E ↔ M ^ 2 % 16 = 1 :=
    even_iff_mod_sixteen_one_of_relation M.primeFactors.card E (M ^ 2) hAdd
  simpa [E] using hParity
-- simp.AI include end: giuga_branch_square_class_parity

theorem giuga_branch_mod_eight_pinned (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (M.primeFactors.card % 4 = 0 →
      (Even (M.primeFactors.filter (fun p => p % 8 = 3 ∨ p % 8 = 5)).card ↔ M % 8 = 7)) ∧
    (M.primeFactors.card % 4 = 2 →
      (Even (M.primeFactors.filter (fun p => p % 8 = 3 ∨ p % 8 = 5)).card ↔ M % 8 = 1)) := by
  have hpinned := giuga_branch_mod_four_pinned M hM hodd hsq h
  have hparity := giuga_branch_square_class_parity M hodd hsq
  have hSqIff : M ^ 2 % 16 = 1 ↔ M % 8 = 1 ∨ M % 8 = 7 := by
    rw [odd_sq_mod_sixteen_class M hodd]
    by_cases hc : M % 8 = 3 ∨ M % 8 = 5
    · rw [if_pos hc]
      constructor
      · norm_num
      · rintro (h1 | h7) <;> rcases hc with (h3 | h5) <;> omega
    · rw [if_neg hc]
      have hmod : M % 8 = 1 ∨ M % 8 = 7 := by
        have hlt : M % 8 < 8 := Nat.mod_lt _ (by norm_num)
        rcases hodd with ⟨k, hk⟩
        omega
      simp [hmod]
  constructor
  · intro hr0
    have hmod4 : M % 4 = 3 := hpinned.1 hr0
    have hsq : M ^ 2 % 16 = 1 ↔ M % 8 = 7 := by
      constructor
      · intro hm1
        rcases hSqIff.mp hm1 with h1 | h7
        · have hred : (M % 8) % 4 = M % 4 := Nat.mod_mod_of_dvd M (by norm_num)
          rw [h1, hmod4] at hred
          norm_num at hred
        · exact h7
      · intro h7
        exact hSqIff.mpr (Or.inr h7)
    exact hparity.trans hsq
  · intro hr2
    have hmod4 : M % 4 = 1 := hpinned.2 hr2
    have hsq : M ^ 2 % 16 = 1 ↔ M % 8 = 1 := by
      constructor
      · intro hm1
        rcases hSqIff.mp hm1 with h1 | h7
        · exact h1
        · have hred : (M % 8) % 4 = M % 4 := Nat.mod_mod_of_dvd M (by norm_num)
          rw [h7, hmod4] at hred
          norm_num at hred
      · intro h1
        exact hSqIff.mpr (Or.inl h1)
    exact hparity.trans hsq
-- simp.AI include end: giuga_branch_mod_eight_pinned

set_option maxHeartbeats 1000000

theorem giuga_branch_mod_eight_card_relation (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    M % 8 = (M.primeFactors.card + 3) % 8 := by
  classical
  let C := (M.primeFactors.filter (fun p => p % 4 = 3)).card
  let E := (M.primeFactors.filter (fun p => p % 8 = 3 ∨ p % 8 = 5)).card
  let B := (M.primeFactors.filter (fun p => p % 8 = 5 ∨ p % 8 = 7)).card
  let D := (M.primeFactors.filter (fun p => p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7)).card

  have hoddmem : ∀ p ∈ M.primeFactors, p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      intro h2
      subst h2
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨c, hc⟩ := hpdvd
      omega
    have hpodd : Odd p := hpprime.odd_of_ne_two hne2
    have hp2 : p % 2 = 1 := Nat.odd_iff.mp hpodd
    have hpar : (p % 8) % 2 = 1 := by
      have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
      obtain ⟨k, hk⟩ := hpodd
      have hlt : p % 8 < 8 := Nat.mod_lt p (by norm_num)
      omega
    have hlt : p % 8 < 8 := Nat.mod_lt p (by norm_num)
    interval_cases h8 : p % 8 <;> simp_all

  have hpoint : ∀ p ∈ M.primeFactors, p % 8 =
      1 + 2 * (if p % 4 = 3 then (1 : ℕ) else 0)
        + 4 * (if p % 8 = 5 ∨ p % 8 = 7 then (1 : ℕ) else 0) := by
    intro p hp
    rcases hoddmem p hp with h1 | h3 | h5 | h7
    · have h4 : p % 4 = 1 := by omega
      simp [h1, h4]
    · have h4 : p % 4 = 3 := by omega
      simp [h3, h4]
    · have h4 : p % 4 = 1 := by omega
      simp [h5, h4]
    · have h4 : p % 4 = 3 := by omega
      simp [h7, h4]

  have hCcount : C = ∑ p ∈ M.primeFactors, (if p % 4 = 3 then (1 : ℕ) else 0) := by
    dsimp [C]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hBcount : B = ∑ p ∈ M.primeFactors,
      (if p % 8 = 5 ∨ p % 8 = 7 then (1 : ℕ) else 0) := by
    dsimp [B]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hEcount : E = ∑ p ∈ M.primeFactors,
      (if p % 8 = 3 ∨ p % 8 = 5 then (1 : ℕ) else 0) := by
    dsimp [E]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hDcount : D = ∑ p ∈ M.primeFactors,
      (if p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 then (1 : ℕ) else 0) := by
    dsimp [D]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]

  have hsum_res : (∑ p ∈ M.primeFactors, p % 8) =
      M.primeFactors.card + 2 * C + 4 * B := by
    have hstep :
        (∑ p ∈ M.primeFactors, (1 + 2 * (if p % 4 = 3 then (1 : ℕ) else 0)
            + 4 * (if p % 8 = 5 ∨ p % 8 = 7 then (1 : ℕ) else 0)))
          = (∑ p ∈ M.primeFactors, (1 : ℕ))
              + 2 * (∑ p ∈ M.primeFactors, (if p % 4 = 3 then (1 : ℕ) else 0))
              + 4 * (∑ p ∈ M.primeFactors,
                  (if p % 8 = 5 ∨ p % 8 = 7 then (1 : ℕ) else 0)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      (∑ p ∈ M.primeFactors, p % 8)
          = ∑ p ∈ M.primeFactors, (1 + 2 * (if p % 4 = 3 then (1 : ℕ) else 0)
              + 4 * (if p % 8 = 5 ∨ p % 8 = 7 then (1 : ℕ) else 0)) := by
              apply Finset.sum_congr rfl
              intro p hp
              exact hpoint p hp
      _ = (∑ p ∈ M.primeFactors, (1 : ℕ))
              + 2 * (∑ p ∈ M.primeFactors, (if p % 4 = 3 then (1 : ℕ) else 0))
              + 4 * (∑ p ∈ M.primeFactors,
                  (if p % 8 = 5 ∨ p % 8 = 7 then (1 : ℕ) else 0)) := hstep
      _ = M.primeFactors.card + 2 * C + 4 * B := by
              rw [← hCcount, ← hBcount]
              simp [Finset.sum_const]

  have hbridge : (∑ p ∈ M.primeFactors, p) % 8 =
      (∑ p ∈ M.primeFactors, p % 8) % 8 := by
    have hdecomp : (∑ p ∈ M.primeFactors, p) =
        8 * (∑ p ∈ M.primeFactors, p / 8) + (∑ p ∈ M.primeFactors, p % 8) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      exact (Nat.div_add_mod p 8).symm
    rw [hdecomp]
    have hcomm : 8 * (∑ p ∈ M.primeFactors, p / 8) + (∑ p ∈ M.primeFactors, p % 8)
        = (∑ p ∈ M.primeFactors, p % 8) + 8 * (∑ p ∈ M.primeFactors, p / 8) := by ring
    rw [hcomm, Nat.add_mul_mod_self_left]

  have hsum8 := giuga_sum_primes_mod_eight M hM hodd h
  have hWeight : (M.primeFactors.card + 2 * C + 4 * B) % 8 = 6 := by
    rw [hbridge, hsum_res] at hsum8
    exact hsum8

  have hBCE : B + E + C = 2 * D := by
    rw [hBcount, hEcount, hCcount, hDcount]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rcases hoddmem p hp with h1 | h3 | h5 | h7
    · have h4 : p % 4 = 1 := by omega
      simp [h1, h4]
    · have h4 : p % 4 = 3 := by omega
      simp [h3, h4]
    · have h4 : p % 4 = 1 := by omega
      simp [h5, h4]
    · have h4 : p % 4 = 3 := by omega
      simp [h7, h4]

  have hBpar : B % 2 = (E + C) % 2 := by omega
  have hWeight2 : (M.primeFactors.card + 2 * C + 4 * (E + C)) % 8 = 6 := by
    omega
  have hrel : (M.primeFactors.card + 6 * C + 4 * E) % 8 = 6 := by
    omega

  have hC4 : C % 4 = 0 ∨ C % 4 = 3 := by
    simpa [C] using giuga_branch_class_count_mod_four M hM hodd hsq h
  have hDich : (M.primeFactors.card % 4 = 0 ∧ Odd C) ∨
      (M.primeFactors.card % 4 = 2 ∧ Even C) := by
    simpa [C] using giuga_branch_class_parity_dichotomy M hM hodd hsq h
  have hPinned := giuga_branch_mod_eight_pinned M hM hodd hsq h
  have hMod4 := giuga_branch_mod_four_pinned M hM hodd hsq h

  rcases hDich with ⟨hr0, hCodd⟩ | ⟨hr2, hCeven⟩
  · have hC2 : C % 2 = 1 := Nat.odd_iff.mp hCodd
    have hCmod : C % 4 = 3 := by omega
    have hM4eq : M % 4 = 3 := hMod4.1 hr0
    by_cases hEvenE : Even E
    · have hEmod : E % 2 = 0 := Nat.even_iff.mp hEvenE
      have hM8eq : M % 8 = 7 := (hPinned.1 hr0).mp hEvenE
      have hcard8 : M.primeFactors.card % 8 = 0 ∨ M.primeFactors.card % 8 = 4 := by omega
      rcases hcard8 with h8 | h8
      · exfalso
        omega
      · omega
    · have hEmod : E % 2 = 1 := by
        have hmodlt : E % 2 < 2 := Nat.mod_lt E (by norm_num)
        have hne0 : E % 2 ≠ 0 := by
          intro h0
          exact hEvenE (Nat.even_iff.mpr h0)
        omega
      have hM8neq7 : M % 8 ≠ 7 := by
        intro hm7
        exact hEvenE ((hPinned.1 hr0).mpr hm7)
      have hM8eq : M % 8 = 3 := by omega
      have hcard8 : M.primeFactors.card % 8 = 0 ∨ M.primeFactors.card % 8 = 4 := by omega
      rcases hcard8 with h8 | h8
      · omega
      · exfalso
        omega
  · have hC2 : C % 2 = 0 := Nat.even_iff.mp hCeven
    have hCmod : C % 4 = 0 := by omega
    have hM4eq : M % 4 = 1 := hMod4.2 hr2
    by_cases hEvenE : Even E
    · have hEmod : E % 2 = 0 := Nat.even_iff.mp hEvenE
      have hM8eq : M % 8 = 1 := (hPinned.2 hr2).mp hEvenE
      have hcard8 : M.primeFactors.card % 8 = 2 ∨ M.primeFactors.card % 8 = 6 := by omega
      rcases hcard8 with h8 | h8
      · exfalso
        omega
      · omega
    · have hEmod : E % 2 = 1 := by
        have hmodlt : E % 2 < 2 := Nat.mod_lt E (by norm_num)
        have hne0 : E % 2 ≠ 0 := by
          intro h0
          exact hEvenE (Nat.even_iff.mpr h0)
        omega
      have hM8neq1 : M % 8 ≠ 1 := by
        intro hm1
        exact hEvenE ((hPinned.2 hr2).mpr hm1)
      have hM8eq : M % 8 = 5 := by omega
      have hcard8 : M.primeFactors.card % 8 = 2 ∨ M.primeFactors.card % 8 = 6 := by omega
      rcases hcard8 with h8 | h8
      · omega
      · exfalso
        omega
-- simp.AI include end: giuga_branch_mod_eight_card_relation

theorem giuga_branch_joint_modulus (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors) :
    M % 521240920200 =
      52922274405 + 130310230050 * ((M.primeFactors.card / 2 + 3) % 4) := by
  have hB := giuga_branch_seventeen_stratum M hsq hM hodd h h3 h5 h7 h11 h13 h17
  have h8 := giuga_branch_mod_eight_card_relation M hM hodd hsq h
  have hce := giuga_branch_card_even M hM hodd hsq h
  set D := M / 130310230050 with hD
  have hMk : M = 130310230050 * D + 52922274405 := by
    have hh := Nat.div_add_mod M 130310230050
    rw [hB] at hh
    rw [← hD] at hh
    exact hh.symm
  have hcard2 : M.primeFactors.card = 2 * (M.primeFactors.card / 2) := by
    have := Nat.div_add_mod M.primeFactors.card 2
    have hev := Nat.even_iff.mp hce
    omega
  have hM8eq : M % 8 = (2 * D + 5) % 8 := by
    rw [hMk]
    have e : 130310230050 * D + 52922274405 =
        8 * (16288778756 * D + 6615284300) + (2 * D + 5) := by ring
    rw [e, mul_add_mod_self_general 8 (16288778756 * D + 6615284300) (2 * D + 5) (by norm_num)]
  have h8' : M % 8 = (2 * (M.primeFactors.card / 2) + 3) % 8 := by
    rw [h8]
    conv_lhs => rw [hcard2]
  have hD4 : D % 4 = (M.primeFactors.card / 2 + 3) % 4 := by
    have h2 : (2 * D + 5) % 8 = (2 * (M.primeFactors.card / 2) + 3) % 8 := by
      rw [← hM8eq, h8']
    exact key_mod4 D (M.primeFactors.card / 2) h2
  have hMeq : M = 521240920200 * (D / 4) + (130310230050 * (D % 4) + 52922274405) := by
    have hDd : D = 4 * (D / 4) + D % 4 := by
      have := Nat.div_add_mod D 4
      omega
    rw [hMk]
    conv_lhs => rw [hDd]
    ring
  have hRlt : 130310230050 * (D % 4) + 52922274405 < 521240920200 := by
    have := Nat.mod_lt D (by norm_num : 0 < 4)
    omega
  have step : M % 521240920200 = 130310230050 * (D % 4) + 52922274405 := by
    rw [hMeq, mul_add_mod_self_general 521240920200 (D / 4)
        (130310230050 * (D % 4) + 52922274405) (by norm_num)]
    rw [Nat.mod_eq_of_lt hRlt]
  rw [step, hD4]
  ring
-- simp.AI include end: giuga_branch_joint_modulus

theorem giuga_branch_card1414_joint_residue (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)
    (hcard : M.primeFactors.card = 1414) :
    M % 521240920200 = 313542734505 := by
  have h3 : (3 : ℕ) ∈ M.primeFactors :=
    giuga_branch_card1414_small_prime_mem_3580 M 3 hM hodd hsq h hcard
      (by norm_num) (by norm_num) (by norm_num)
  have h5 : (5 : ℕ) ∈ M.primeFactors :=
    giuga_branch_card1414_small_prime_mem_3580 M 5 hM hodd hsq h hcard
      (by norm_num) (by norm_num) (by norm_num)
  have h7 : (7 : ℕ) ∈ M.primeFactors :=
    giuga_branch_card1414_small_prime_mem_3580 M 7 hM hodd hsq h hcard
      (by norm_num) (by norm_num) (by norm_num)
  have h11 : (11 : ℕ) ∈ M.primeFactors :=
    giuga_branch_card1414_small_prime_mem_3580 M 11 hM hodd hsq h hcard
      (by norm_num) (by norm_num) (by norm_num)
  have h13 : (13 : ℕ) ∈ M.primeFactors :=
    giuga_branch_card1414_small_prime_mem_3580 M 13 hM hodd hsq h hcard
      (by norm_num) (by norm_num) (by norm_num)
  have h17 : (17 : ℕ) ∈ M.primeFactors :=
    giuga_branch_card1414_small_prime_mem_3580 M 17 hM hodd hsq h hcard
      (by norm_num) (by norm_num) (by norm_num)
  have hj := giuga_branch_joint_modulus M hM hodd hsq h h3 h5 h7 h11 h13 h17
  rw [hcard] at hj
  norm_num at hj ⊢
  exact hj
-- simp.AI include end: giuga_branch_card1414_joint_residue

theorem giuga_branch_card1414_free_residue (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)
    (hcard : M.primeFactors.card = 1414) :
    (((Finset.range 3581).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id / 255255) *
        (M / ((Finset.range 3581).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id) % 2042040 = 1228351 := by
  set S : Finset ℕ := (Finset.range 3581).filter (fun q => Nat.Prime q ∧ q ≠ 2)
  have hSsub : S ⊆ M.primeFactors := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hlt := Finset.mem_range.mp hq'.1
    exact giuga_branch_card1414_small_prime_mem_3580 M q hM hodd hsq h hcard hq'.2.1 hq'.2.2 (by omega)
  have hPdvd : S.prod id ∣ M := by
    rw [prod_primeFactors_squarefree M hsq]
    exact Finset.prod_dvd_prod_of_subset S M.primeFactors id hSsub
  have hPf : S.prod id * (M / S.prod id) = M := Nat.mul_div_cancel' hPdvd
  have h255sub : ({3, 5, 7, 11, 13, 17} : Finset ℕ) ⊆ S := by
    intro q hq
    have hq' : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      exact hq
    have hqS : q ∈ (Finset.range 3581).filter (fun x => Nat.Prime x ∧ x ≠ 2) := by
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide
    exact hqS
  have h255dvd : (255255 : ℕ) ∣ S.prod id := by
    have hsub := Finset.prod_dvd_prod_of_subset ({3, 5, 7, 11, 13, 17} : Finset ℕ) S id h255sub
    have hval : ({3, 5, 7, 11, 13, 17} : Finset ℕ).prod id = 255255 := by decide
    rwa [hval] at hsub
  have hP255 : S.prod id = 255255 * (S.prod id / 255255) := by
    have hh := Nat.div_mul_cancel h255dvd
    rw [mul_comm] at hh
    exact hh.symm
  set x : ℕ := (S.prod id / 255255) * (M / S.prod id) with hxdef
  have hMx : 255255 * x = M := by
    rw [hxdef, ← mul_assoc, ← hP255, hPf]
  have hres : M % 521240920200 = 313542734505 :=
    giuga_branch_card1414_joint_residue M hM hodd hsq h hcard
  have hkey : (255255 : ℕ) * x % ((255255 : ℕ) * 2042040) = (255255 : ℕ) * 1228351 := by
    have e1 : (521240920200 : ℕ) = 255255 * 2042040 := by norm_num
    have e2 : (313542734505 : ℕ) = 255255 * 1228351 := by norm_num
    rw [← hMx, e1, e2] at hres
    exact hres
  have hmul := Nat.mul_mod_mul_left 255255 x 2042040
  rw [hkey] at hmul
  exact Nat.mul_left_cancel (by norm_num : 0 < 255255) hmul.symm
