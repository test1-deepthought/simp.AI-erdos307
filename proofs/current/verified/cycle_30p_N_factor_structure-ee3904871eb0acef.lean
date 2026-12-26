import Mathlib

private lemma pow_le_prod_of_le (s : Finset ℕ) (a : ℕ) (h : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ ∏ x ∈ s, x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s' hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, pow_succ,
        Nat.mul_comm (a ^ s'.card) a]
      have hx' : a ≤ x := h x (Finset.mem_insert_self x s')
      have ih' : a ^ s'.card ≤ ∏ y ∈ s', y := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      exact Nat.mul_le_mul hx' ih'

theorem cycle_30p_N_factor_structure (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    r ^ (N.primeFactors.card - 1) ≤ N / r := by
  classical
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrpos : 0 < r := hpr.pos
  have hprod : ∏ q ∈ N.primeFactors, q = N := Nat.prod_primeFactors_of_squarefree hsq
  have hsplit : N = r * ∏ q ∈ N.primeFactors.erase r, q := by
    conv_lhs => rw [← hprod]
    rw [Finset.mul_prod_erase N.primeFactors (fun x => x) hr]
  have hdiv : N / r = ∏ q ∈ N.primeFactors.erase r, q := by
    conv_lhs => rw [hsplit]
    exact Nat.mul_div_cancel_left _ hrpos
  have hcard : (N.primeFactors.erase r).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hr
  rw [← hcard, hdiv]
  exact pow_le_prod_of_le _ r (fun q hq => hrmin q (Finset.mem_of_mem_erase hq))