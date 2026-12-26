
theorem primeFactors_247 : (247 : ℕ).primeFactors = {13, 19} := by
  rw [← Nat.toFinset_factors]
  simp
