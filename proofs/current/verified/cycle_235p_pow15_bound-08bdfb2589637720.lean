import Mathlib


-- simp.AI include begin: cycle_30p_N_factor_structure sha256=ee3904871eb0aceff8c4ecf0e16d3106ae9cba5231092aa08bfab0d3770299f3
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
-- simp.AI include end: cycle_30p_N_factor_structure

theorem cycle_235p_pow15_bound (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hcard : 16 ≤ N.primeFactors.card) : r ^ 15 ≤ 31 * p + 30 := by
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have h1 : r ^ (N.primeFactors.card - 1) ≤ N / r :=
    cycle_30p_N_factor_structure p N r hp hp7 hsq hN hderiv hr hrmin
  have h2 : 15 ≤ N.primeFactors.card - 1 := by omega
  have h3 : r ^ 15 ≤ r ^ (N.primeFactors.card - 1) :=
    Nat.pow_le_pow_right hpr.pos h2
  have h4 : N / r ≤ N := Nat.div_le_self N r
  calc r ^ 15 ≤ r ^ (N.primeFactors.card - 1) := h3
    _ ≤ N / r := h1
    _ ≤ N := h4
    _ = 31 * p + 30 := hN
