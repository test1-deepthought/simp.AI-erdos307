
theorem primeFactors_210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
  rw [← Nat.toFinset_factors]
  simp

theorem primeFactors_247 : (247 : ℕ).primeFactors = {13, 19} := by
  rw [← Nat.toFinset_factors]
  simp

theorem ratio_bound_composite_successor_210 :
    (∑ p ∈ (210 : ℕ).primeFactors, 210 / p) = 247 ∧
    (1 : ℚ) < (∑ p ∈ (210 : ℕ).primeFactors, (p : ℚ)⁻¹) ∧
    Nat.Coprime 210 247 ∧
    (∑ p ∈ (210 : ℕ).primeFactors, (p : ℚ)⁻¹) *
      (∑ q ∈ (247 : ℕ).primeFactors, (q : ℚ)⁻¹) < 1 := by
  have h1 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := primeFactors_210
  have h2 : (247 : ℕ).primeFactors = {13, 19} := primeFactors_247
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]
    norm_num
  · rw [h1]
    norm_num
  · decide
  · rw [h1, h2]
    norm_num
