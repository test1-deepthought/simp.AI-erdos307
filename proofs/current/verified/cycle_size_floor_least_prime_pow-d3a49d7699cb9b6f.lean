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

theorem cycle_size_floor_least_prime_pow (M N r k : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ p ∈ M.primeFactors, r ≤ p)
    (hk : M.primeFactors.card = k) : r ^ k ≤ M := by
  have hprod : M.primeFactors.prod id = M := Nat.prod_primeFactors_of_squarefree hsqM
  have h := pow_card_le_prod_aux M.primeFactors r hrmin
  calc r ^ k = r ^ M.primeFactors.card := by rw [hk]
    _ ≤ ∏ x ∈ M.primeFactors, x := h
    _ = M := hprod
