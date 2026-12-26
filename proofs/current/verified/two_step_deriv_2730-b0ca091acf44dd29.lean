import Mathlib

theorem primeFactors_2730 : (2730 : ℕ).primeFactors = {2, 3, 5, 7, 13} := by
  rw [← Nat.toFinset_factors]
  simp

theorem primeFactors_3421 : (3421 : ℕ).primeFactors = {11, 311} := by
  rw [← Nat.toFinset_factors]
  simp

theorem two_step_deriv_2730 :
    (∑ p ∈ (2730 : ℕ).primeFactors, 2730 / p) = 3421 ∧
    (∑ q ∈ (3421 : ℕ).primeFactors, 3421 / q) = 322 ∧
    322 < 2730 := by
  have h1 : (2730 : ℕ).primeFactors = {2, 3, 5, 7, 13} := primeFactors_2730
  have h2 : (3421 : ℕ).primeFactors = {11, 311} := primeFactors_3421
  refine ⟨?_, ?_, by norm_num⟩
  · rw [h1]
    norm_num
  · rw [h2]
    norm_num
