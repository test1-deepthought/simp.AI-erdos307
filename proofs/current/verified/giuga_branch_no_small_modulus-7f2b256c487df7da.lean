-- simp.AI include begin: giuga_branch_mod_two_modulus_lower_bound sha256=8c40aa76505b55c9d9b59e990112d31431126afcb18a1db3f5b46549b8f1da59
-- simp.AI include begin: giuga_branch_mod_two_forces_sub_two sha256=c2c5fd3820239586db0e0b610f0dc21a1f8ae53a16ed2975c44f4895288c5d8d
theorem giuga_branch_mod_two_forces_sub_two
    (M q : ℕ) (hq : Nat.Prime q) (hq2 : Nat.Prime (M - 2)) (hmod : M % q = 2) :
    q = M - 2 := by
  have hqpos : 0 < q := hq.pos
  have hlt : M % q < q := Nat.mod_lt M hqpos
  rw [hmod] at hlt
  have hdecomp : M = q * (M / q) + M % q := (Nat.div_add_mod M q).symm
  rw [hmod] at hdecomp
  have hsub : M - 2 = q * (M / q) := by omega
  have hdvd : q ∣ M - 2 := ⟨M / q, hsub⟩
  rcases (Nat.dvd_prime hq2).mp hdvd with h1 | h2
  · exact absurd h1 hq.ne_one
  · exact h2
-- simp.AI include end: giuga_branch_mod_two_forces_sub_two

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

theorem giuga_branch_mod_two_modulus_lower_bound
    (M q : ℕ) (hsq : Squarefree M) (hnot2 : ¬ (2 ∣ M))
    (hq : Nat.Prime q) (hq2 : Nat.Prime (M - 2)) (hmod : M % q = 2) :
    3 ^ M.primeFactors.card ≤ q + 2 := by
  have hqeq : q = M - 2 := giuga_branch_mod_two_forces_sub_two M q hq hq2 hmod
  have hMge : 4 ≤ M := by
    have h2 : 2 ≤ M - 2 := hq2.two_le
    omega
  have hq2eq : q + 2 = M := by omega
  have hbound : 3 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p := by
    refine pow_card_le_prod_aux M.primeFactors 3 ?_
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hdvd
      exact hnot2 hdvd
    have htwo := hpp.two_le
    omega
  have hprod : (∏ p ∈ M.primeFactors, p) = M := (prod_primeFactors_squarefree M hsq).symm
  calc 3 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p := hbound
    _ = M := hprod
    _ = q + 2 := hq2eq.symm
-- simp.AI include end: giuga_branch_mod_two_modulus_lower_bound

theorem giuga_branch_no_small_modulus
    (M q : ℕ) (hodd : Odd M) (hsq : Squarefree M) (hcard : 20 ≤ M.primeFactors.card)
    (hq : Nat.Prime q) (hq2 : Nat.Prime (M - 2)) (hmod : M % q = 2) :
    3 ^ 20 ≤ q + 2 := by
  have hb : 3 ^ M.primeFactors.card ≤ q + 2 :=
    giuga_branch_mod_two_modulus_lower_bound M q hsq hodd.not_two_dvd_nat hq hq2 hmod
  have h20 : (3 : ℕ) ^ 20 ≤ 3 ^ M.primeFactors.card := by
    apply pow_le_pow_right₀ (by norm_num) hcard
  exact le_trans h20 hb
