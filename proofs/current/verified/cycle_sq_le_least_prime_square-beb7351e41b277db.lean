import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- simp.AI include begin: cycle_quotient_coupling_identity sha256=7b601ab0ee644ed4745a84ed4fbd10208a6e5c346a7e68f46934a61bcb902ade
theorem cycle_quotient_coupling_identity (M N r s u v : ℕ) (h1 : r * N = M + r ^ 2 * u) (h2 : s * M = N + s ^ 2 * v) : (r * s - 1) * N = s ^ 2 * v + s * r ^ 2 * u := by
  have hX : r * s * N = N + (s ^ 2 * v + s * r ^ 2 * u) := by
    calc r * s * N = s * (r * N) := by ring
      _ = s * (M + r ^ 2 * u) := by rw [h1]
      _ = s * M + s * (r ^ 2 * u) := by ring
      _ = (N + s ^ 2 * v) + s * (r ^ 2 * u) := by rw [h2]
      _ = N + (s ^ 2 * v + s * r ^ 2 * u) := by ring
  rw [Nat.sub_one_mul]
  omega
-- simp.AI include end: cycle_quotient_coupling_identity


set_option autoImplicit false in
theorem cycle_sq_le_least_prime_square (M N r s u v : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hr : 2 ≤ r) (hs : 2 ≤ s) (h1 : r * N = M + r ^ 2 * u) (h2 : s * M = N + s ^ 2 * v) : (r * s - 1) * N = s ^ 2 * v + s * r ^ 2 * u := by
  have localFact0 := @cycle_quotient_coupling_identity
  intros
  first | solve_by_elim (config := { maxDepth := 8 }) | omega | linarith | grind only
