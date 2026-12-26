import Mathlib

theorem pow_card_le_prod_aux (s : Finset ℕ) (a : ℕ) (hs : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, pow_succ']
      have hxle : a ≤ x := hs x (Finset.mem_insert_self x s)
      have hs' : ∀ y ∈ s, a ≤ y := fun y hy => hs y (Finset.mem_insert_of_mem hy)
      calc a * a ^ s.card = a * a ^ s.card := rfl
        _ ≤ x * ∏ y ∈ s, y := Nat.mul_le_mul hxle (ih hs')

theorem giuga_least_prime_power_bound (M p : ℕ) (hsq : Squarefree M)
    (hp : p ∈ M.primeFactors) (hpmin : ∀ q ∈ M.primeFactors, p ≤ q) :
    p ^ (M.primeFactors.card - 1) ≤ M / p := by
  have hprod : ∏ q ∈ M.primeFactors, q = M := Nat.prod_primeFactors_of_squarefree hsq
  have hsplit : M = p * ∏ q ∈ M.primeFactors.erase p, q := by
    conv_lhs => rw [← hprod]
    exact (Finset.mul_prod_erase M.primeFactors id hp).symm
  have hp0 : 0 < p := Nat.pos_of_mem_primeFactors hp
  have hdiv : M / p = ∏ q ∈ M.primeFactors.erase p, q := by
    conv_lhs => rw [hsplit]
    exact Nat.mul_div_cancel_left _ hp0
  have hcard : (M.primeFactors.erase p).card = M.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hp
  have hbound : p ^ (M.primeFactors.erase p).card ≤ ∏ q ∈ M.primeFactors.erase p, q :=
    pow_card_le_prod_aux (M.primeFactors.erase p) p
      (fun q hq => hpmin q (Finset.mem_of_mem_erase hq))
  rw [hcard] at hbound
  rw [hdiv]
  exact hbound
