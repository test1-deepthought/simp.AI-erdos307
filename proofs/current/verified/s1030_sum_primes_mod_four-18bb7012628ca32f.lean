import Mathlib

-- simp.AI include begin: s1030_sum_primes_mod_eight sha256=1a155f0412838645c3eba8552766c4e7167e8dc22aa948a01a51f216df40be3b
theorem s1030_sum_primes_mod_eight (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    Nat.ModEq 8 (2 * (∑ p ∈ s.primeFactors, p) + s) 7 := by
  classical
  set P := s.primeFactors with hP
  set d := ∑ p ∈ P, s / p with hd
  set T := ∑ p ∈ P, p with hT
  have hBeq : 10 * d + 9 = 23 * s := by
    rw [hd, hP]
    exact hB
  have hsodd2 : s % 2 = 1 := by omega
  have hsodd : Odd s := Nat.odd_iff.mpr hsodd2
  have sqeight : ∀ p : ℕ, Odd p → (p * p) % 8 = 1 := by
    intro p hp
    obtain ⟨k, rfl⟩ := hp
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
    have hsq : (2 * k + 1) * (2 * k + 1) = 8 * m + 1 := by
      have hkk : k * (k + 1) = m + m := hm
      nlinarith
    rw [hsq]
    omega
  have hkey : ∀ p ∈ P, (s / p) % 8 = (s * p) % 8 := by
    intro p hp
    have hpdvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
    have hpodd : Odd p := Odd.of_dvd_nat hsodd hpdvd
    have hpmul : p * (s / p) = s := Nat.mul_div_cancel' hpdvd
    have hp2 : (p * p) % 8 = 1 := sqeight p hpodd
    have step : s * p = (p * (s / p)) * p := by rw [hpmul]
    have hmul : s * p = (p * p) * (s / p) := by
      rw [step]; ring
    rw [hmul, Nat.mul_mod (p * p) (s / p) 8, hp2]
    omega
  have hsum : d % 8 = (s * T) % 8 := by
    have h1 : Nat.ModEq 8 (∑ p ∈ P, s / p) (∑ p ∈ P, s * p) :=
      Nat.ModEq.sum (fun p hp => hkey p hp)
    have h2 : ∑ p ∈ P, s * p = s * T := by
      rw [hT, Finset.mul_sum]
    have h3 : Nat.ModEq 8 (∑ p ∈ P, s / p) (s * T) := by
      rw [← h2]; exact h1
    rw [hd]; exact h3
  have hstep1 : (2 * d + 1) % 8 = (7 * s) % 8 := by omega
  have heven : (2 * (s * T)) % 8 = (2 * d) % 8 := by
    have a1 : (2 * (s * T)) % 8 = (2 * ((s * T) % 8)) % 8 := by
      rw [Nat.mul_mod 2 (s * T) 8]
    have a2 : (2 * d) % 8 = (2 * (d % 8)) % 8 := by
      rw [Nat.mul_mod 2 d 8]
    rw [a1, a2, ← hsum]
  have hstep2 : (2 * (s * T) + 1) % 8 = (7 * s) % 8 := by
    have b1 : (2 * (s * T) + 1) % 8 = ((2 * (s * T)) % 8 + 1) % 8 := by
      rw [Nat.add_mod (2 * (s * T)) 1 8]
    have b2 : ((2 * d) % 8 + 1) % 8 = (2 * d + 1) % 8 := by
      rw [Nat.add_mod (2 * d) 1 8]
    rw [b1, heven, b2, hstep1]
  have hs2 : (s * s) % 8 = 1 := sqeight s hsodd
  have hC : Nat.ModEq 8 (2 * (s * T) + 1) (7 * s) := hstep2
  have hmul1 : Nat.ModEq 8 ((2 * (s * T) + 1) * s) ((7 * s) * s) :=
    Nat.ModEq.mul hC (show Nat.ModEq 8 s s from rfl)
  have hL : (2 * (s * T) + 1) * s = 2 * s * s * T + s := by ring
  have hR : (7 * s) * s = 7 * (s * s) := by ring
  rw [hL, hR] at hmul1
  have hs2eq : Nat.ModEq 8 (s * s) 1 := hs2
  have hT1 : Nat.ModEq 8 ((s * s) * T) (1 * T) :=
    Nat.ModEq.mul hs2eq (show Nat.ModEq 8 T T from rfl)
  have hT2 : Nat.ModEq 8 ((s * s) * T) T := by simpa using hT1
  have hT5 : Nat.ModEq 8 (2 * s * s * T + s) (2 * T + s) := by
    have h := Nat.ModEq.mul hT2 (show Nat.ModEq 8 2 2 from rfl)
    have e1 : 2 * s * s * T + s = s * s * T * 2 + s := by ring
    have e2 : T * 2 + s = 2 * T + s := by ring
    rw [e1, ← e2]
    exact Nat.ModEq.add h (show Nat.ModEq 8 s s from rfl)
  have h7 : Nat.ModEq 8 (7 * (s * s)) 7 := by
    have h := Nat.ModEq.mul (show Nat.ModEq 8 7 7 from rfl) hs2eq
    simpa using h
  have hW : Nat.ModEq 8 (2 * T + s) 7 :=
    (Nat.ModEq.symm hT5).trans (Nat.ModEq.trans hmul1 h7)
  exact hW
-- simp.AI include end: s1030_sum_primes_mod_eight

-- simp.AI include begin: s1030_mod_forty sha256=855f81fa517a33b5639d08fae77f2bdc90f8d03f82e5d9fc17e416e6b49be1d9
-- simp.AI include begin: s1030_sum_primes_mod_eight sha256=1a155f0412838645c3eba8552766c4e7167e8dc22aa948a01a51f216df40be3b
private lemma prod_mod_four_odd (P : Finset ℕ) (hodd : ∀ a ∈ P, a % 2 = 1) :
    (∏ a ∈ P, a) % 4 = (1 + 2 * (P.filter (fun a => a % 4 = 3)).card) % 4 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    have hP : ∀ x ∈ P, x % 2 = 1 := fun x hx => hodd x (Finset.mem_insert_of_mem hx)
    have ih' := ih hP
    have ha2 : a % 2 = 1 := hodd a (Finset.mem_insert_self a P)
    have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
    rw [Finset.prod_insert ha, Finset.filter_insert]
    rcases ha4 with h1 | h3
    · have hf : ¬ (a % 4 = 3) := by omega
      rw [if_neg hf, Nat.mul_mod, h1, ih']
      omega
    · rw [if_pos h3]
      have hnotmem : a ∉ P.filter (fun a => a % 4 = 3) := by
        simp [Finset.mem_filter, ha]
      rw [Finset.card_insert_of_notMem hnotmem, Nat.mul_mod, h3, ih']
      omega

-- simp.AI include begin: s1030_deriv_mod_two sha256=8c58a2427993dd389d1c69e6d44386ab986fd045575f598abf9f30f62e9b3960
theorem s1030_deriv_mod_two (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p) :
    (∑ p ∈ s.primeFactors, s / p) % 2 = s.primeFactors.card % 2 := by
  have hsne : s ≠ 0 := hsq.ne_zero
  have hnodvd2 : ¬ (2 ∣ s) := by
    intro hd
    have hmem : (2 : ℕ) ∈ s.primeFactors := Nat.prime_two.mem_primeFactors hd hsne
    have h7 := hpr 2 hmem
    norm_num at h7
  have hterm : ∀ p ∈ s.primeFactors, (s / p) % 2 = 1 := by
    intro p hp
    have hpdvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
    have hppos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    have hsp : s = p * (s / p) := (Nat.mul_div_cancel' hpdvd).symm
    by_contra hcon
    have hmod0 : (s / p) % 2 = 0 := by omega
    have h2dvd : 2 ∣ s / p := Nat.dvd_iff_mod_eq_zero.mpr hmod0
    have h2s : 2 ∣ s := by
      rw [hsp, mul_comm]
      exact dvd_mul_of_dvd_left h2dvd p
    exact hnodvd2 h2s
  have hstep : ∀ p ∈ s.primeFactors, s / p = 2 * ((s / p) / 2) + 1 := by
    intro p hp
    have h := hterm p hp
    omega
  calc (∑ p ∈ s.primeFactors, s / p) % 2
      = (∑ p ∈ s.primeFactors, (2 * ((s / p) / 2) + 1)) % 2 := by
          rw [Finset.sum_congr rfl hstep]
    _ = (2 * (∑ p ∈ s.primeFactors, ((s / p) / 2)) + s.primeFactors.card) % 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            smul_eq_mul, mul_one]
    _ = s.primeFactors.card % 2 := by omega
-- simp.AI include end: s1030_deriv_mod_two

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

-- simp.AI include begin: primeFactors_odd_mod_two sha256=9f3ddb31272558be205ff738161174421e0ef82cd5bee6049bbd818506debf58
theorem primeFactors_odd_mod_two (N q : ℕ) (hN : Odd N) (hq : q ∈ N.primeFactors) :
    q % 2 = 1 := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hqne : q ≠ 2 := by
    intro h2
    rw [h2] at hqdvd
    exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr hqdvd)
  exact Nat.odd_iff.mp (hqp.odd_of_ne_two hqne)
-- simp.AI include end: primeFactors_odd_mod_two

private lemma ten_mul_add_nine_mod_four (d : ℕ) : (10 * d + 9) % 4 = (2 * d + 1) % 4 := by omega
private lemma twenty_three_mod_four (s : ℕ) : (23 * s) % 4 = (3 * s) % 4 := by omega
private lemma two_mul_odd_mod_four (x y : ℕ) (h : x % 2 = y % 2) :
    (2 * x + 1) % 4 = (2 * y + 1) % 4 := by omega

private lemma odd_mod_four_cases (p : ℕ) (h : p % 2 = 1) : p % 4 = 1 ∨ p % 4 = 3 := by omega

private lemma parity_of_key (n1 n3 : ℕ)
    (key : (2 * (n1 + n3) + 1) % 4 = (3 * ((1 + 2 * n3) % 4)) % 4) :
    n1 % 2 = 1 := by
  have hn3s : n3 % 2 = 0 ∨ n3 % 2 = 1 := by omega
  rcases hn3s with h3 | h3
  · have hr : (1 + 2 * n3) % 4 = 1 := by omega
    have hval : (3 * ((1 + 2 * n3) % 4)) % 4 = 3 := by rw [hr]
    rw [hval] at key
    omega
  · have hr : (1 + 2 * n3) % 4 = 3 := by omega
    have hval : (3 * ((1 + 2 * n3) % 4)) % 4 = 1 := by rw [hr]
    rw [hval] at key
    omega

theorem s1030_ones_mod_four_odd (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    Odd ((s.primeFactors.filter (fun p => p % 4 = 1)).card) := by
  classical
  have hodd : ∀ p ∈ s.primeFactors, p % 2 = 1 := by
    intro p hp
    have hp7 : 7 ≤ p := hpr p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    rcases hpp.eq_two_or_odd with h2 | h
    · omega
    · exact h
  have hderiv2 : (∑ p ∈ s.primeFactors, s / p) % 2 = s.primeFactors.card % 2 :=
    s1030_deriv_mod_two s hsq hpr
  have hprod : s = ∏ p ∈ s.primeFactors, p := prod_primeFactors_squarefree s hsq
  have hmod4prod : s % 4 = (1 + 2 * (s.primeFactors.filter (fun p => p % 4 = 3)).card) % 4 := by
    conv_lhs => rw [hprod]
    exact prod_mod_four_odd s.primeFactors hodd
  have hcard : s.primeFactors.card =
      (s.primeFactors.filter (fun p => p % 4 = 1)).card
      + (s.primeFactors.filter (fun p => p % 4 = 3)).card := by
    have hunion : s.primeFactors =
        s.primeFactors.filter (fun p => p % 4 = 1)
        ∪ s.primeFactors.filter (fun p => p % 4 = 3) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have h2 := hodd p hp
        rcases odd_mod_four_cases p h2 with h1 | h3
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr ⟨hp, h3⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint (s.primeFactors.filter (fun p => p % 4 = 1))
        (s.primeFactors.filter (fun p => p % 4 = 3)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h3
      omega
    have hh := Finset.card_union_of_disjoint hdisj
    rw [← hunion] at hh
    exact hh
  have hcong : (2 * s.primeFactors.card + 1) % 4 = (3 * s) % 4 := by
    have e1 : (10 * (∑ p ∈ s.primeFactors, s / p) + 9) % 4
        = (2 * (∑ p ∈ s.primeFactors, s / p) + 1) % 4 := ten_mul_add_nine_mod_four _
    have e2 : (23 * s) % 4 = (3 * s) % 4 := twenty_three_mod_four s
    have e3 : (2 * (∑ p ∈ s.primeFactors, s / p) + 1) % 4
        = (2 * s.primeFactors.card + 1) % 4 := two_mul_odd_mod_four _ _ hderiv2
    have h1 : (10 * (∑ p ∈ s.primeFactors, s / p) + 9) % 4 = (23 * s) % 4 := by rw [hB]
    calc (2 * s.primeFactors.card + 1) % 4
        = (2 * (∑ p ∈ s.primeFactors, s / p) + 1) % 4 := by rw [e3]
      _ = (10 * (∑ p ∈ s.primeFactors, s / p) + 9) % 4 := by rw [e1]
      _ = (23 * s) % 4 := h1
      _ = (3 * s) % 4 := e2
  have key : (2 * ((s.primeFactors.filter (fun p => p % 4 = 1)).card
        + (s.primeFactors.filter (fun p => p % 4 = 3)).card) + 1) % 4
      = (3 * ((1 + 2 * (s.primeFactors.filter (fun p => p % 4 = 3)).card) % 4)) % 4 := by
    have hc := hcong
    rw [hcard] at hc
    rw [Nat.mul_mod] at hc
    rw [show (3 : ℕ) % 4 = 3 from by norm_num] at hc
    rw [hmod4prod] at hc
    exact hc
  exact Nat.odd_iff.mpr (parity_of_key _ _ key)
-- simp.AI include end: s1030_ones_mod_four_odd

-- simp.AI include begin: s1030_card_parity_mod_twenty sha256=9ba7c1d3b0b4d4342f63cf211d7db7116d05b2cb48ab8bb1cd834c83bd2c58cd
-- card parity to mod-20 corollary for the (10,23) corridor companion s
private lemma s1030_card_parity_setup : True := trivial

-- simp.AI include begin: s1030_mod_twenty_of_deriv_parity sha256=d0593d3b88e8cdd4d86d87ed2aaf5681edf6c9c4d81de8817f58257cb9beb8b4
-- mod-20 residue corollary of the corridor derivative parity
private lemma s1030_mod20_setup : True := trivial

-- simp.AI include begin: s1030_deriv_odd_iff_mod_four sha256=87ecb7393e1747a5de543f2b6b685ccd269c9cf23bab5e10cfa149c03bdcaedc
private lemma s1030_m4_parity_aux (c1 c3 : ℕ) (hc1 : c1 % 2 = 1) :
    ((c1 + c3) % 2 = 1) ↔ ((1 + 2 * c3) % 4 = 1) := by
  constructor <;> intro h <;> omega

-- simp.AI include begin: s1030_ones_mod_four_odd sha256=be0bed76b1e0842bed683af91795e0206a7b56758456aa07f89405a66c5b56da
theorem s1030_deriv_odd_iff_mod_four (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    (∑ p ∈ s.primeFactors, s / p) % 2 = 1 ↔ s % 4 = 1 := by
  classical
  have hodd : ∀ p ∈ s.primeFactors, p % 2 = 1 := by
    intro p hp
    have hp7 : 7 ≤ p := hpr p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    rcases hpp.eq_two_or_odd with h2 | h
    · omega
    · exact h
  have hderiv2 : (∑ p ∈ s.primeFactors, s / p) % 2 = s.primeFactors.card % 2 :=
    s1030_deriv_mod_two s hsq hpr
  have hones : Odd ((s.primeFactors.filter (fun p => p % 4 = 1)).card) :=
    s1030_ones_mod_four_odd s hsq hpr hB
  have hprod : s = ∏ p ∈ s.primeFactors, p := prod_primeFactors_squarefree s hsq
  have hmod4prod : s % 4 = (1 + 2 * (s.primeFactors.filter (fun p => p % 4 = 3)).card) % 4 := by
    conv_lhs => rw [hprod]
    exact prod_mod_four_odd s.primeFactors hodd
  have hcard : s.primeFactors.card =
      (s.primeFactors.filter (fun p => p % 4 = 1)).card
      + (s.primeFactors.filter (fun p => p % 4 = 3)).card := by
    have hunion : (s.primeFactors.filter (fun p => p % 4 = 1)).card
        + (s.primeFactors.filter (fun p => p % 4 = 3)).card
        = (s.primeFactors.filter (fun p => p % 4 = 1) ∪ s.primeFactors.filter (fun p => p % 4 = 3)).card := by
      rw [Finset.card_union_of_disjoint]
      rw [Finset.disjoint_filter]
      intro p _ h1 h3
      omega
    have heq : s.primeFactors.filter (fun p => p % 4 = 1) ∪ s.primeFactors.filter (fun p => p % 4 = 3)
        = s.primeFactors := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        have h2 := hodd p hp
        rcases odd_mod_four_cases p h2 with h1 | h3
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr ⟨hp, h3⟩
    rw [heq] at hunion
    exact hunion.symm
  have hc1 : (s.primeFactors.filter (fun p => p % 4 = 1)).card % 2 = 1 :=
    Nat.odd_iff.mp hones
  rw [hderiv2, hcard, hmod4prod]
  exact s1030_m4_parity_aux _ _ hc1
-- simp.AI include end: s1030_deriv_odd_iff_mod_four

-- simp.AI include begin: s1030_mod_ten sha256=abe521687e6aa59c17c52fd57849103ecc644ab7d16dfc820f08137c7b30841d
theorem s1030_mod_ten (s : ℕ) (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    s % 10 = 3 := by
  have h : 23 * s = 10 * (∑ p ∈ s.primeFactors, s / p) + 9 := hB.symm
  omega
-- simp.AI include end: s1030_mod_ten
theorem s1030_mod_twenty_of_deriv_parity (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    ((∑ p ∈ s.primeFactors, s / p) % 2 = 1 → s % 20 = 13) ∧
    ((∑ p ∈ s.primeFactors, s / p) % 2 = 0 → s % 20 = 3) := by
  have h10 : s % 10 = 3 := s1030_mod_ten s hB
  have hiff : (∑ p ∈ s.primeFactors, s / p) % 2 = 1 ↔ s % 4 = 1 :=
    s1030_deriv_odd_iff_mod_four s hsq hpr hB
  constructor
  · intro hd
    have h4 : s % 4 = 1 := hiff.mp hd
    omega
  · intro hd
    have h4ne : s % 4 ≠ 1 := by
      intro h1
      have h2 := hiff.mpr h1
      omega
    omega
-- simp.AI include end: s1030_mod_twenty_of_deriv_parity
theorem s1030_card_parity_mod_twenty (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    (s.primeFactors.card % 2 = 1 → s % 20 = 13) ∧
    (s.primeFactors.card % 2 = 0 → s % 20 = 3) := by
  have h2 : (∑ p ∈ s.primeFactors, s / p) % 2 = s.primeFactors.card % 2 :=
    s1030_deriv_mod_two s hsq hpr
  have h20 := s1030_mod_twenty_of_deriv_parity s hsq hpr hB
  constructor
  · intro hc
    apply h20.1
    rw [h2]
    exact hc
  · intro hc
    apply h20.2
    rw [h2]
    exact hc
-- simp.AI include end: s1030_card_parity_mod_twenty

theorem s1030_mod_forty (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    s % 40 = 3 + 10 * (s.primeFactors.card % 4) := by
  classical
  set P := s.primeFactors with hP
  have h8 := s1030_sum_primes_mod_eight s hsq hpr hB
  have hAodd0 := s1030_ones_mod_four_odd s hsq hpr hB
  have h20 := s1030_card_parity_mod_twenty s hsq hpr hB
  rw [← hP] at h8 hAodd0 h20
  have hpm4 : ∀ p ∈ P, p % 4 = 1 ∨ p % 4 = 3 := by
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp7 : 7 ≤ p := hpr p hp
    have hodd : Odd p := by
      rcases hpp.eq_two_or_odd with h | h
      · omega
      · exact Nat.odd_iff.mpr h
    have h2 : p % 2 = 1 := Nat.odd_iff.mp hodd
    have hlt := Nat.mod_lt p (show 0 < 4 by norm_num)
    omega
  set A := (P.filter (fun p => p % 4 = 1)).card with hAdef
  set B := (P.filter (fun p => p % 4 = 3)).card with hBdef
  have hunion : P = P.filter (fun p => p % 4 = 1) ∪ P.filter (fun p => p % 4 = 3) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases hpm4 p hp with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint (P.filter (fun p => p % 4 = 1)) (P.filter (fun p => p % 4 = 3)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  have hcard : P.card = A + B := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hTmod4 : (∑ p ∈ P, p) % 4 = (A + 3 * B) % 4 := by
    have h1 : Nat.ModEq 4 (∑ p ∈ P, p) (∑ p ∈ P, p % 4) :=
      Nat.ModEq.sum (fun p hp => by
        show p % 4 = (p % 4) % 4
        exact (Nat.mod_eq_of_lt (Nat.mod_lt p (show 0 < 4 by norm_num))).symm)
    have hsplit : (∑ p ∈ P, p % 4)
        = (∑ p ∈ P.filter (fun p => p % 4 = 1), p % 4)
          + (∑ p ∈ P.filter (fun p => p % 4 = 3), p % 4) := by
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj]
    have hA1 : (∑ p ∈ P.filter (fun p => p % 4 = 1), p % 4) = A := by
      rw [hAdef]
      have hc : ∀ p ∈ P.filter (fun p => p % 4 = 1), p % 4 = 1 := by
        intro p hp; rw [Finset.mem_filter] at hp; exact hp.2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
    have hB1 : (∑ p ∈ P.filter (fun p => p % 4 = 3), p % 4) = 3 * B := by
      rw [hBdef]
      have hc : ∀ p ∈ P.filter (fun p => p % 4 = 3), p % 4 = 3 := by
        intro p hp; rw [Finset.mem_filter] at hp; exact hp.2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1, hsplit, hA1, hB1]
  have hAodd : Odd A := by rw [hAdef]; exact hAodd0
  obtain ⟨tA, htA⟩ := hAodd
  have hT4 : (∑ p ∈ P, p) % 4 = (3 * P.card + 2) % 4 := by
    rw [hTmod4]
    have he : 3 * P.card + 2 = (A + 3 * B) + 4 * (tA + 1) := by omega
    rw [he, Nat.add_mul_mod_self_left]
  set c := P.card % 4 with hcdef
  have hc_lt : c < 4 := by rw [hcdef]; exact Nat.mod_lt _ (by norm_num)
  have hc_decomp : P.card = 4 * (P.card / 4) + c := by
    rw [hcdef]; exact (Nat.div_add_mod _ 4).symm
  have hmod3c : (3 * P.card + 2) % 4 = (3 * c + 2) % 4 := by
    rw [hc_decomp]
    have e : 3 * (4 * (P.card / 4) + c) + 2 = (3 * c + 2) + 4 * (3 * (P.card / 4)) := by ring
    rw [e, Nat.add_mul_mod_self_left]
  have hstep : (2 * (∑ p ∈ P, p) + s) % 8 = (2 * ((∑ p ∈ P, p) % 4) + s) % 8 := by
    have hd : (∑ p ∈ P, p) = 4 * ((∑ p ∈ P, p) / 4) + (∑ p ∈ P, p) % 4 :=
      (Nat.div_add_mod _ 4).symm
    conv_lhs => rw [hd]
    have he : 2 * (4 * ((∑ p ∈ P, p) / 4) + (∑ p ∈ P, p) % 4) + s
        = (2 * ((∑ p ∈ P, p) % 4) + s) + 8 * ((∑ p ∈ P, p) / 4) := by ring
    rw [he, Nat.add_mul_mod_self_left]
  have hk2 : (2 * ((3 * c + 2) % 4) + s) % 8 = 7 := by
    have h8eq : (2 * (∑ p ∈ P, p) + s) % 8 = 7 := by
      have h8c := h8
      unfold Nat.ModEq at h8c
      norm_num at h8c
      exact h8c
    have h8' := h8eq
    rw [hstep, hT4, hmod3c] at h8'
    simpa using h8'
  have hs_decomp : s = 8 * (s / 8) + s % 8 := (Nat.div_add_mod s 8).symm
  have hs8_lt : s % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hs8form : s % 8 = (3 + 2 * c) % 8 := by
    have hkk := hk2
    have hred : (2 * ((3 * c + 2) % 4) + s) % 8
        = (2 * ((3 * c + 2) % 4) + s % 8) % 8 := by
      conv_lhs => rw [hs_decomp]
      have he : 2 * ((3 * c + 2) % 4) + (8 * (s / 8) + s % 8)
          = (2 * ((3 * c + 2) % 4) + s % 8) + 8 * (s / 8) := by ring
      rw [he, Nat.add_mul_mod_self_left]
    rw [hred] at hkk
    have hclt := hc_lt
    interval_cases c <;> omega
  have hus : s = 40 * (s / 40) + (s % 40) := (Nat.div_add_mod s 40).symm
  have hsmod20 : (s % 40) % 20 = s % 20 := by
    conv_rhs => rw [hus]
    have e : 40 * (s / 40) + s % 40 = s % 40 + 20 * (2 * (s / 40)) := by ring
    rw [e, Nat.add_mul_mod_self_left]
  have hsmod8 : (s % 40) % 8 = s % 8 := by
    conv_rhs => rw [hus]
    have e : 40 * (s / 40) + s % 40 = s % 40 + 8 * (5 * (s / 40)) := by ring
    rw [e, Nat.add_mul_mod_self_left]
  have hu_lt : s % 40 < 40 := Nat.mod_lt _ (by norm_num)
  have hu20_decomp : s % 40 = 20 * ((s % 40) / 20) + (s % 40) % 20 :=
    (Nat.div_add_mod _ 20).symm
  have hu8_decomp : s % 40 = 8 * ((s % 40) / 8) + (s % 40) % 8 :=
    (Nat.div_add_mod _ 8).symm
  interval_cases c
  · have hcard2 : P.card % 2 = 0 := by omega
    have hs20 : s % 20 = 3 := h20.2 hcard2
    norm_num at hs8form ⊢
    omega
  · have hcard2 : P.card % 2 = 1 := by omega
    have hs20 : s % 20 = 13 := h20.1 hcard2
    norm_num at hs8form ⊢
    omega
  · have hcard2 : P.card % 2 = 0 := by omega
    have hs20 : s % 20 = 3 := h20.2 hcard2
    norm_num at hs8form ⊢
    omega
  · have hcard2 : P.card % 2 = 1 := by omega
    have hs20 : s % 20 = 13 := h20.1 hcard2
    norm_num at hs8form ⊢
    omega
-- simp.AI include end: s1030_mod_forty

theorem s1030_sum_primes_mod_four (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    ((∑ p ∈ s.primeFactors, p) + s.primeFactors.card) % 4 = 2 := by
  have h8 := s1030_sum_primes_mod_eight s hsq hpr hB
  have h40 := s1030_mod_forty s hsq hpr hB
  rw [Nat.ModEq] at h8
  norm_num at h8
  have hs8 : s % 8 = (3 + 10 * (s.primeFactors.card % 4)) % 8 := by
    have hmod : (s % 40) % 8 = s % 8 := Nat.mod_mod_of_dvd s (by norm_num : 8 ∣ 40)
    rw [← hmod, h40]
  have hc : s.primeFactors.card % 4 = 0 ∨ s.primeFactors.card % 4 = 1 ∨
      s.primeFactors.card % 4 = 2 ∨ s.primeFactors.card % 4 = 3 := by omega
  rcases hc with h | h | h | h <;> (rw [h] at hs8; norm_num at hs8; omega)
