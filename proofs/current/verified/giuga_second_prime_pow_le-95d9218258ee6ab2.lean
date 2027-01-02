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
