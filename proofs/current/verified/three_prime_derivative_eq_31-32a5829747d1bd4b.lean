theorem three_prime_derivative_eq_31 : (∑ p ∈ (30 : ℕ).primeFactors, 30 / p) = 31 := by
  have h : (30 : ℕ).primeFactors = {2, 3, 5} := by norm_num [Nat.primeFactors]
  rw [h]
  norm_num
