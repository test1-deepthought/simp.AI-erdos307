import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_c8ad48f703b80b884e68cc83 : ((∀ (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), r ^ 19 ≤ M / r ∧ r ∣ M / r + 4 ∧ r ^ 18 ≤ 4 * r + 1) ∧ (∀ (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), ¬ (r ^ 19 ≤ M / r ∧ r ∣ M / r + 4 ∧ r ^ 18 ≤ 4 * r + 1))) → (∀ (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), False) := by
  intro h
  have h1 : ∀ (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), r ^ 19 ≤ M / r ∧ r ∣ M / r + 4 ∧ r ^ 18 ≤ 4 * r + 1 := h.1
  have h2 : ∀ (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), ¬ (r ^ 19 ≤ M / r ∧ r ∣ M / r + 4 ∧ r ^ 18 ≤ 4 * r + 1) := h.2
  intro M r hM hsq hodd hcard hr hrmin hderiv
  exact (h2 M r hM hsq hodd hcard hr hrmin hderiv) (h1 M r hM hsq hodd hcard hr hrmin hderiv)
