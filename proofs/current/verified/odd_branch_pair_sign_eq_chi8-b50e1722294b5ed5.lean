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

-- simp.AI include begin: odd_branch_global_product_eq_chi8 sha256=47fdaa53cb395643baa61c66121d7bc3f923b1c5f23aa9cc1be864133064f542
-- simp.AI include begin: odd_branch_legendre_cofactor_eq_chi8 sha256=9bdcea7bea112b06236aa8f3eaf482005ef8128061750386b6ec0fef65c7e3db
-- simp.AI include begin: odd_branch_legendre_cofactor_eq_neg_two sha256=173061cfa847a74ac07942ce16cee7d2790acb000506d7e31cdfb53c7bbbc48e
-- simp.AI include begin: odd_branch_legendre_neg_two_cofactor sha256=fbb85be22e6ed863a3be6fa8dd7844151e73d81350bbda6270a7bd6953b53731
-- simp.AI include begin: odd_branch_prime_dvd_q1_square_plus_twice_cofactor sha256=ffc3d0a8ecc361702614b2bd35d8abaf3b47a1455505ce23f70e9097e6374330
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

theorem odd_branch_prime_dvd_q1_square_plus_twice_cofactor
    (m q1 q2 p : ℕ) (hsqm : Squarefree m)
    (hsum : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hp : p ∈ m.primeFactors) :
    p ∣ q1 ^ 2 + 2 * (m / p) := by
  have hpdiv : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hm0 : m % p = 0 := Nat.mod_eq_zero_of_dvd hpdiv
  have hDmod : (∑ r ∈ m.primeFactors, m / r) % p = (m / p) % p :=
    sum_div_mod_prime_of_mem_primeFactors m p hsqm hp
  have hprod : (q1 * q2) % p = (2 * (m / p)) % p := by
    rw [hsplit, Nat.add_mod, hm0, Nat.zero_add]
    simp [Nat.mul_mod, hDmod]
  have hsumprod : q1 * q2 + q1 ^ 2 = 2 * m * q1 := by
    calc q1 * q2 + q1 ^ 2 = q1 * (q2 + q1) := by ring
      _ = q1 * (2 * m) := by rw [add_comm q2 q1, hsum]
      _ = 2 * m * q1 := by ring
  have hpdiv2 : p ∣ 2 * m * q1 := by
    rcases hpdiv with ⟨k, hk⟩
    exact ⟨2 * k * q1, by rw [hk]; ring⟩
  have hzero : (q1 * q2 + q1 ^ 2) % p = 0 := by
    rw [hsumprod]
    exact Nat.mod_eq_zero_of_dvd hpdiv2
  have hmodadd : (q1 * q2 + q1 ^ 2) % p
      = (2 * (m / p) + q1 ^ 2) % p := by
    rw [Nat.add_mod, hprod, ← Nat.add_mod]
  have hzero2 : (2 * (m / p) + q1 ^ 2) % p = 0 := by
    rw [← hmodadd, hzero]
  have hswap : (q1 ^ 2 + 2 * (m / p)) % p = 0 := by
    rw [Nat.add_comm]
    exact hzero2
  exact Nat.dvd_of_mod_eq_zero hswap
-- simp.AI include end: odd_branch_prime_dvd_q1_square_plus_twice_cofactor

theorem odd_branch_legendre_neg_two_cofactor
    (m q1 q2 p : ℕ) [Fact (Nat.Prime p)] (hsqm : Squarefree m)
    (hsum : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hp : p ∈ m.primeFactors)
    (hq1cop : Nat.Coprime q1 m) :
    legendreSym p (-2 * ((m / p : ℕ) : ℤ)) = 1 := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hpdiv : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  let c : ℕ := m / p
  have hcong : p ∣ q1 ^ 2 + 2 * c := by
    simpa [c] using
      (odd_branch_prime_dvd_q1_square_plus_twice_cofactor m q1 q2 p hsqm hsum hsplit hp)
  let a : ℤ := -2 * (c : ℤ)
  have hcast : ((q1 ^ 2 + 2 * c : ℕ) : ZMod p) = 0 := by
    exact (ZMod.natCast_eq_zero_iff _ _).2 hcong
  have hcast' : (q1 : ZMod p) ^ 2 + 2 * (c : ZMod p) = 0 := by
    simpa using hcast
  have ha_cast : (a : ZMod p) = -2 * (c : ZMod p) := by
    dsimp [a]
    push_cast
    ring
  have hxy : (q1 : ZMod p) ^ 2 - (a : ZMod p) * (1 : ZMod p) ^ 2 = 0 := by
    have hgoal_eq : (q1 : ZMod p) ^ 2 - (a : ZMod p) * (1 : ZMod p) ^ 2
        = (q1 : ZMod p) ^ 2 + 2 * ((m / p : ℕ) : ZMod p) := by
      rw [ha_cast]
      ring
    rw [hgoal_eq]
    exact hcast'
  have ha : (a : ZMod p) ≠ 0 := by
    intro hzero
    have hsq : (q1 : ZMod p) ^ 2 = 0 := by
      simpa [hzero] using hxy
    have hsqcast : ((q1 ^ 2 : ℕ) : ZMod p) = 0 := by
      simpa using hsq
    have hp_dvd_q1_sq : p ∣ q1 ^ 2 := (ZMod.natCast_eq_zero_iff _ _).1 hsqcast
    have hp_dvd_q1 : p ∣ q1 := by
      have hq : p ∣ q1 * q1 := by simpa [pow_two] using hp_dvd_q1_sq
      rcases hp_prime.dvd_mul.mp hq with h | h
      · exact h
      · exact h
    have hpgcd : p ∣ Nat.gcd q1 m := Nat.dvd_gcd hp_dvd_q1 hpdiv
    rw [hq1cop] at hpgcd
    exact hp_prime.ne_one (Nat.dvd_one.mp hpgcd)
  have hy : (1 : ZMod p) ≠ 0 := one_ne_zero
  exact legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero (p := p) (a := a) ha hy hxy
-- simp.AI include end: odd_branch_legendre_neg_two_cofactor

theorem odd_branch_legendre_cofactor_eq_neg_two
    (m q1 q2 p : ℕ) [Fact (Nat.Prime p)] (hsqm : Squarefree m)
    (hsum : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hp : p ∈ m.primeFactors)
    (hq1cop : Nat.Coprime q1 m) :
    legendreSym p ((m / p : ℕ) : ℤ) = legendreSym p (-2 : ℤ) := by
  let c : ℕ := m / p
  have hlocal : legendreSym p (-2 * (c : ℤ)) = 1 := by
    simpa [c] using
      (odd_branch_legendre_neg_two_cofactor m q1 q2 p hsqm hsum hsplit hp hq1cop)
  have hmul : legendreSym p (-2 : ℤ) * legendreSym p (c : ℤ) = 1 := by
    rw [← legendreSym.mul]
    exact hlocal
  change legendreSym p ((c : ℕ) : ℤ) = legendreSym p (-2 : ℤ)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨hL, hM⟩ | ⟨hL, hM⟩
  · rw [hL, hM]
  · rw [hL, hM]
-- simp.AI include end: odd_branch_legendre_cofactor_eq_neg_two

theorem odd_branch_legendre_cofactor_eq_chi8
    (m q1 q2 p : ℕ) [Fact (Nat.Prime p)] (hsqm : Squarefree m)
    (hsum : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hp : p ∈ m.primeFactors)
    (hq1cop : Nat.Coprime q1 m)
    (hp2 : p ≠ 2) :
    legendreSym p ((m / p : ℕ) : ℤ) = ZMod.χ₈' (p : ZMod 8) := by
  rw [odd_branch_legendre_cofactor_eq_neg_two m q1 q2 p hsqm hsum hsplit hp hq1cop]
  exact legendreSym.at_neg_two hp2
-- simp.AI include end: odd_branch_legendre_cofactor_eq_chi8

-- simp.AI include begin: prod_chi8_primeFactors sha256=9e303622fd878d57f11f0eb35f1b681f8a91929556287dac08eae2fa6a3215b8
-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_chi8_primeFactors (m : ℕ) (hsqm : Squarefree m) :
    (∏ p ∈ m.primeFactors, ZMod.χ₈' (p : ZMod 8)) = ZMod.χ₈' (m : ZMod 8) := by
  conv_rhs => rw [prod_primeFactors_squarefree m hsqm]
  rw [Nat.cast_prod]
  exact (map_prod ZMod.χ₈' (fun p : ℕ => (p : ZMod 8)) (m.primeFactors)).symm
-- simp.AI include end: prod_chi8_primeFactors

theorem odd_branch_global_product_eq_chi8
    (m q1 q2 : ℕ) (hsqm : Squarefree m) (hm_odd : Odd m)
    (hsum : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1cop : Nat.Coprime q1 m) :
    (∏ p ∈ m.primeFactors, jacobiSym ((m / p : ℕ) : ℤ) p) =
      ZMod.χ₈' (m : ZMod 8) := by
  have hfactor : ∀ p ∈ m.primeFactors,
      jacobiSym ((m / p : ℕ) : ℤ) p = ZMod.χ₈' (p : ZMod 8) := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
    have hp2 : p ≠ 2 := by
      intro hp2eq
      have h2mem : 2 ∈ m.primeFactors := by simpa [hp2eq] using hp
      have h2dvd : 2 ∣ m := Nat.dvd_of_mem_primeFactors h2mem
      rcases h2dvd with ⟨k, hk⟩
      rcases hm_odd with ⟨r, hr⟩
      omega
    rw [← jacobiSym.legendreSym.to_jacobiSym p ((m / p : ℕ) : ℤ)]
    exact odd_branch_legendre_cofactor_eq_chi8 m q1 q2 p hsqm hsum hsplit hp hq1cop hp2
  calc
    (∏ p ∈ m.primeFactors, jacobiSym ((m / p : ℕ) : ℤ) p)
        = ∏ p ∈ m.primeFactors, ZMod.χ₈' (p : ZMod 8) := by
            refine Finset.prod_congr rfl ?_
            intro p hp
            exact hfactor p hp
    _ = ZMod.χ₈' (m : ZMod 8) := prod_chi8_primeFactors m hsqm
-- simp.AI include end: odd_branch_global_product_eq_chi8

theorem odd_branch_pair_sign_eq_chi8
    (m q1 q2 : ℕ) (hsqm : Squarefree m) (hm_odd : Odd m)
    (hsum : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1cop : Nat.Coprime q1 m) :
    (-1 : ℤ) ^ Nat.choose ((m.primeFactors.filter (fun p => p % 4 = 3)).card) 2
      = ZMod.χ₈' (m : ZMod 8) := by
  have hprime : ∀ p ∈ m.primeFactors, Nat.Prime p := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  have hodd : ∀ p ∈ m.primeFactors, p ≠ 2 := by
    intro p hp hp2
    have h2mem : 2 ∈ m.primeFactors := by simpa [hp2] using hp
    have h2dvd : 2 ∣ m := Nat.dvd_of_mem_primeFactors h2mem
    rcases hm_odd with ⟨k, hk⟩
    rcases h2dvd with ⟨t, ht⟩
    omega
  calc
    (-1 : ℤ) ^ Nat.choose ((m.primeFactors.filter (fun p => p % 4 = 3)).card) 2
        = (∏ p ∈ m.primeFactors, ∏ q ∈ m.primeFactors.erase p, jacobiSym (q : ℤ) p) := by
            exact (ordered_pair_jacobi_product_eq_sign m.primeFactors hprime hodd).symm
    _ = (∏ p ∈ m.primeFactors, jacobiSym ((m / p : ℕ) : ℤ) p) := by
            exact (global_product_expand_ordered m hsqm).symm
    _ = ZMod.χ₈' (m : ZMod 8) := by
            exact odd_branch_global_product_eq_chi8 m q1 q2 hsqm hm_odd hsum hsplit hq1cop
