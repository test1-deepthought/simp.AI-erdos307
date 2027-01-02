-- simp.AI include begin: giuga_branch_class_count_mod_four sha256=28781c0f021407557653e922ecdce8f19e4817bb00068314ffc37b7a110caab7
-- simp.AI include begin: giuga_branch_product_eq_neg_one_pow_card sha256=bf88acce6d48c16186ed33442ddca7c5c1e4afffc97250d1de294f2a127ed27f
-- global product via chi4

-- simp.AI include begin: giuga_branch_jacobi_cofactor_eq_neg_one sha256=76e072e0a491234a1b90164b7c2588def01aeb6342830d710d95ae52ef767ce3
-- local quadratic-residue identity on a Giuga branch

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

-- simp.AI include begin: giuga_branch_cofactor_class_relation sha256=08528346665a1a27b2b5947fc5f2b4e8290a0950adae10476c333f1a64be929f
theorem giuga_branch_cofactor_class_relation (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (hsq : Squarefree M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (M % 4 = 1 →
      (M.primeFactors.filter (fun p => (M / p) % 4 = 3)).card =
        (M.primeFactors.filter (fun p => p % 4 = 3)).card) ∧
    (M % 4 = 3 →
      (M.primeFactors.filter (fun p => (M / p) % 4 = 3)).card =
        M.primeFactors.card - (M.primeFactors.filter (fun p => p % 4 = 3)).card) := by
  have odd_mod4 : ∀ n : ℕ, Odd n → n % 4 = 1 ∨ n % 4 = 3 := by
    intro n hn
    rcases hn with ⟨k, rfl⟩
    rcases Nat.even_or_odd k with hk | hk
    · rcases hk with ⟨a, rfl⟩
      left
      omega
    · rcases hk with ⟨a, rfl⟩
      right
      omega
  have hpodd : ∀ p ∈ M.primeFactors, Odd p := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpprime, hpdvd, _⟩
    rcases hpprime.eq_two_or_odd with h2 | ho
    · subst p
      rcases hodd with ⟨k, hk⟩
      rcases hpdvd with ⟨t, ht⟩
      omega
    · exact Nat.odd_iff.mpr ho
  have hp4 : ∀ p ∈ M.primeFactors, p % 4 = 1 ∨ p % 4 = 3 := by
    intro p hp
    exact odd_mod4 p (hpodd p hp)
  have hcof : ∀ p ∈ M.primeFactors, (M / p) % 4 = (M * p) % 4 := by
    intro p hp
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hmul : p * (M / p) = M := Nat.mul_div_cancel' hpdvd
    have hxlt : (M / p) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hMlt : M % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hmod : (p * (M / p)) % 4 = ((p % 4) * ((M / p) % 4)) % 4 := Nat.mul_mod p (M / p) 4
    have hmod2 : (M * p) % 4 = ((M % 4) * (p % 4)) % 4 := Nat.mul_mod M p 4
    have hMleft : (p * (M / p)) % 4 = M % 4 := by rw [hmul]
    rcases hp4 p hp with hp1 | hp3
    · have hleft : (1 * ((M / p) % 4)) % 4 = (M / p) % 4 := by
        rw [one_mul]
        exact Nat.mod_eq_of_lt hxlt
      have hm1 : M % 4 = (M / p) % 4 := by
        rw [← hMleft, hmod, hp1]
        exact hleft
      have hm2 : (M * p) % 4 = M % 4 := by
        rw [hmod2, hp1]
        simp
      exact hm1.symm.trans hm2.symm
    · have hm1 : (M / p) % 4 = (3 * (M % 4)) % 4 := by
        have h1 : (3 * ((M / p) % 4)) % 4 = M % 4 := by
          rw [← hMleft, hmod, hp3]
        have h2 : (3 * ((3 * ((M / p) % 4)) % 4)) % 4 = (3 * (M % 4)) % 4 := by
          rw [h1]
        have h3 : (3 * ((3 * ((M / p) % 4)) % 4)) % 4 = (M / p) % 4 := by
          have hx := Nat.mod_eq_of_lt hxlt
          norm_num [Nat.mul_mod] at h2 ⊢
          omega
        exact h3.symm.trans h2
      have hm2 : (M * p) % 4 = (3 * (M % 4)) % 4 := by
        rw [hmod2, hp3, Nat.mul_comm (M % 4) 3]
      exact hm1.trans hm2.symm
  constructor
  · intro hM1
    have hpred : ∀ p ∈ M.primeFactors, ((M / p) % 4 = 3 ↔ p % 4 = 3) := by
      intro p hp
      rw [hcof p hp, Nat.mul_mod, hM1]
      rcases hp4 p hp with hp1 | hp3
      · rw [hp1]
      · rw [hp3]
    have hfilter : M.primeFactors.filter (fun p => (M / p) % 4 = 3) =
        M.primeFactors.filter (fun p => p % 4 = 3) := by
      apply Finset.ext
      intro p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, h3⟩
        exact ⟨hp, (hpred p hp).mp h3⟩
      · rintro ⟨hp, h3⟩
        exact ⟨hp, (hpred p hp).mpr h3⟩
    rw [hfilter]
  · intro hM3
    have hpred : ∀ p ∈ M.primeFactors, ((M / p) % 4 = 3 ↔ p % 4 = 1) := by
      intro p hp
      rw [hcof p hp, Nat.mul_mod, hM3]
      rcases hp4 p hp with hp1 | hp3
      · rw [hp1]
        norm_num
      · rw [hp3]
        norm_num
    have hfilter1 : M.primeFactors.filter (fun p => (M / p) % 4 = 3) =
        M.primeFactors.filter (fun p => p % 4 = 1) := by
      apply Finset.ext
      intro p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, h3⟩
        exact ⟨hp, (hpred p hp).mp h3⟩
      · rintro ⟨hp, h1⟩
        exact ⟨hp, (hpred p hp).mpr h1⟩
    have hfilter2 : M.primeFactors.filter (fun p => p % 4 = 1) =
        M.primeFactors.filter (fun p => ¬ p % 4 = 3) := by
      apply Finset.ext
      intro p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, h1⟩
        refine ⟨hp, ?_⟩
        omega
      · rintro ⟨hp, hn3⟩
        refine ⟨hp, ?_⟩
        rcases hp4 p hp with hp1 | hp3
        · exact hp1
        · exact absurd hp3 hn3
    have hsum := Finset.card_filter_add_card_filter_not (s := M.primeFactors)
      (p := fun p => p % 4 = 3)
    rw [hfilter1, hfilter2]
    omega
-- simp.AI include end: giuga_branch_cofactor_class_relation

theorem giuga_branch_cofactor_class_count_mod_four (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : ((M.primeFactors.filter (fun p => (M / p) % 4 = 3)).card % 4 = 0 ∧ M % 4 = 1) ∨ ((M.primeFactors.filter (fun p => (M / p) % 4 = 3)).card % 4 = 1 ∧ M % 4 = 3) := by
  let r := M.primeFactors.card
  let c := (M.primeFactors.filter (fun p => p % 4 = 3)).card
  let k := (M.primeFactors.filter (fun p => (M / p) % 4 = 3)).card
  have hc : c % 4 = 0 ∨ c % 4 = 3 := by
    simpa [c] using giuga_branch_class_count_mod_four M hM hodd hsq h
  have hp : (r % 4 = 0 ∧ Odd c) ∨ (r % 4 = 2 ∧ Even c) := by
    simpa [r, c] using giuga_branch_class_parity_dichotomy M hM hodd hsq h
  have hpin : (r % 4 = 0 → M % 4 = 3) ∧ (r % 4 = 2 → M % 4 = 1) := by
    simpa [r] using giuga_branch_mod_four_pinned M hM hodd hsq h
  have hrel : (M % 4 = 1 → k = c) ∧ (M % 4 = 3 → k = r - c) := by
    simpa [k, c, r] using giuga_branch_cofactor_class_relation M hM hodd hsq h
  rcases hc with hc0 | hc3
  · have hnotOdd : ¬ Odd c := by
      rintro ⟨t, ht⟩
      omega
    have hr2 : r % 4 = 2 := by
      rcases hp with ⟨_, hOdd⟩ | ⟨hr2, _⟩
      · exact False.elim (hnotOdd hOdd)
      · exact hr2
    have hM1 : M % 4 = 1 := hpin.2 hr2
    have hk0 : k = c := hrel.1 hM1
    have hkmod : k % 4 = 0 := by
      rw [hk0]
      exact hc0
    refine Or.inl ?_
    constructor
    · simpa [k] using hkmod
    · exact hM1
  · have hnotEven : ¬ Even c := by
      rintro ⟨t, ht⟩
      omega
    have hr0 : r % 4 = 0 := by
      rcases hp with ⟨hr0, _⟩ | ⟨_, hEven⟩
      · exact hr0
      · exact False.elim (hnotEven hEven)
    have hM3 : M % 4 = 3 := hpin.1 hr0
    have hk1 : k = r - c := hrel.2 hM3
    have hcle : c ≤ r := by
      dsimp [c, r]
      exact Finset.card_filter_le _ _
    have hsubmod : (r - c) % 4 = 1 := by
      omega
    have hkmod : k % 4 = 1 := by
      rw [hk1]
      exact hsubmod
    refine Or.inr ?_
    constructor
    · simpa [k] using hkmod
    · exact hM3
