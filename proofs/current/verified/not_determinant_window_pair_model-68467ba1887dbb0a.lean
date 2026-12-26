import Mathlib

theorem not_determinant_window_pair_model : ¬ ((2 : ℕ) * 31 = 30 + 2 ^ 2 * 8 ∧ (3 : ℕ) * 30 = 31 + 3 ^ 2 * 9 ∧ Nat.Prime 2 ∧ Nat.Prime 3 ∧ Squarefree (30 : ℕ) ∧ Squarefree (31 : ℕ) ∧ Nat.Coprime 30 31 ∧ (2 : ℕ) ∣ 30 ∧ (3 : ℕ) ∣ 31 ∧ 2 ^ 2 ≤ 30 ∧ 3 ^ 2 ≤ 31 ∧ (30 : ℕ).primeFactors.card = 3 ∧ (31 : ℕ).primeFactors.card = 1 ∧ (∑ p ∈ (30 : ℕ).primeFactors, 30 / p) = 31 ∧ (∑ q ∈ (31 : ℕ).primeFactors, 31 / q) = 1 ∧ (1 : ℕ) ≠ 30) := by
  intro h
  have h2 : (3 : ℕ) * 30 = 31 + 3 ^ 2 * 9 := h.2.1
  norm_num at h2
