import Mathlib

theorem q30_value : (∑ r ∈ (15 : ℕ).primeFactors, 15 / r) * (∑ r ∈ (10 : ℕ).primeFactors, 10 / r) * (∑ r ∈ (6 : ℕ).primeFactors, 6 / r) = 280 := by
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h2 : Nat.Prime 2 := by norm_num
  have h15 : (15 : ℕ).primeFactors = {3, 5} := by
    have e : (15 : ℕ) = 3 * 5 := rfl
    rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num)]
    simp [Nat.Prime.primeFactors h3, Nat.Prime.primeFactors h5]
  have h10 : (10 : ℕ).primeFactors = {2, 5} := by
    have e : (10 : ℕ) = 2 * 5 := rfl
    rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num)]
    simp [Nat.Prime.primeFactors h2, Nat.Prime.primeFactors h5]
  have h6 : (6 : ℕ).primeFactors = {2, 3} := by
    have e : (6 : ℕ) = 2 * 3 := rfl
    rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num)]
    simp [Nat.Prime.primeFactors h2, Nat.Prime.primeFactors h3]
  rw [h15, h10, h6]
  norm_num