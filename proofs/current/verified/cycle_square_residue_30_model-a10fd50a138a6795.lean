import Mathlib

theorem cycle_square_residue_30_model : (∑ p ∈ (30 : ℕ).primeFactors, (30 / p) ^ 2) % 30 = 31 ^ 2 % 30 ∧ (∑ p ∈ (210 : ℕ).primeFactors, (210 / p) ^ 2) % 210 = 247 ^ 2 % 210 := by
  constructor <;> norm_num [Nat.primeFactors]