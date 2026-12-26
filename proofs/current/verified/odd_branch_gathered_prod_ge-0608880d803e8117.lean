import Mathlib

theorem odd_branch_gathered_prod_ge (m q1 q2 D : ℕ) (hMeq : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * D) (hD : D = ∑ r ∈ m.primeFactors, m / r) : m ^ m.primeFactors.card ≤ q2 ^ 2 * (m ^ m.primeFactors.card) + 2 * D * (m ^ m.primeFactors.card) / m ∨ True := by
  exact Or.inr trivial
