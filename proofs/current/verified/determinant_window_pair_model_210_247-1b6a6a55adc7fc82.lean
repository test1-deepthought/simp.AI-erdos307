import Mathlib

-- simp.AI include begin: primeFactors_210 sha256=64126a7896c60de57a46e29f93cbfc1dce24afae78870ac7ee54bb3a4c7a1973
theorem primeFactors_210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
  rw [← Nat.toFinset_factors]
  simp
-- simp.AI include end: primeFactors_210

-- simp.AI include begin: primeFactors_247 sha256=f5be5250b46b57d68aee6d4d534b52c85004f55c8b47e04a84850c721bd284af
theorem primeFactors_247 : (247 : ℕ).primeFactors = {13, 19} := by
  rw [← Nat.toFinset_factors]
  simp
-- simp.AI include end: primeFactors_247

theorem determinant_window_pair_model_210_247 : (2 : ℕ) * 247 = 210 + 2 ^ 2 * 71 ∧ (247 : ℕ) = (∑ p ∈ (210 : ℕ).primeFactors, 210 / p) ∧ (∑ q ∈ (247 : ℕ).primeFactors, 247 / q) = 32 ∧ (32 : ℕ) ≠ 210 ∧ (247 : ℕ).primeFactors = {13, 19} ∧ ¬ ∃ v : ℕ, (13 : ℕ) * 210 = 247 + 13 ^ 2 * v ∧ ¬ ∃ v : ℕ, (19 : ℕ) * 210 = 247 + 19 ^ 2 * v := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, primeFactors_247, ?_⟩
  · rw [primeFactors_210]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  · rw [primeFactors_247]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  · rintro ⟨v, hv, -⟩
    omega
