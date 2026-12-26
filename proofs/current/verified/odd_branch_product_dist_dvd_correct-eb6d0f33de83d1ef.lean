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
theorem odd_branch_product_dist_dvd_correct (m q2 : ℕ) (hsq : Squarefree m) :
    (∏ p ∈ m.primeFactors, (q2 ^ 2 * p + 2 * m))
      = m * ∏ p ∈ m.primeFactors, (q2 ^ 2 + 2 * (m / p)) := by
  have hterm : ∀ p ∈ m.primeFactors, (q2 ^ 2 * p + 2 * m) = p * (q2 ^ 2 + 2 * (m / p)) := by
    intro p hp
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
    calc q2 ^ 2 * p + 2 * m = q2 ^ 2 * p + 2 * (p * (m / p)) := by rw [hmul]
      _ = p * (q2 ^ 2 + 2 * (m / p)) := by ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
    (prod_primeFactors_squarefree m hsq).symm]
