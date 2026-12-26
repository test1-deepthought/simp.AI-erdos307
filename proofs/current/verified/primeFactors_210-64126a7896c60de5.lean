
theorem primeFactors_210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
  rw [← Nat.toFinset_factors]
  simp
