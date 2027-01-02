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

theorem prod_chi8_primeFactors (m : ℕ) (hsqm : Squarefree m) :
    (∏ p ∈ m.primeFactors, ZMod.χ₈' (p : ZMod 8)) = ZMod.χ₈' (m : ZMod 8) := by
  conv_rhs => rw [prod_primeFactors_squarefree m hsqm]
  rw [Nat.cast_prod]
  exact (map_prod ZMod.χ₈' (fun p : ℕ => (p : ZMod 8)) (m.primeFactors)).symm
