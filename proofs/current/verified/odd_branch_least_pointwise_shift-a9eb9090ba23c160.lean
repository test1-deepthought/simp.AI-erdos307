import Mathlib

theorem odd_branch_least_pointwise_shift (m q2 : ℕ) (r : ℕ) : r ∣ q2 ^ 2 + 2 * (m / r) → r ∣ q2 ^ 2 + 2 * (∑ s ∈ m.primeFactors, m / s) → ∀ d : ℕ, r ∣ q2 ^ 2 + 2 * (m / r + d) → r ∣ q2 ^ 2 + 2 * (∑ s ∈ m.primeFactors, m / s) + 2 * d := by
  intro h1 h2 d h3
  have h3' : r ∣ (q2 ^ 2 + 2 * (m / r)) + 2 * d := by
    simpa [mul_add, add_assoc] using h3
  have hd : r ∣ 2 * d := (Nat.dvd_add_right h1).mp h3'
  exact Nat.dvd_add h2 hd
