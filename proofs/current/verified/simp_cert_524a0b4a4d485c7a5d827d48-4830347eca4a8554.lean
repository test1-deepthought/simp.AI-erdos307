import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_524a0b4a4d485c7a5d827d48 : ((∀ (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), False) ∧ (∀ (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), 20 ≤ M.primeFactors.card)) → (∀ (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), False) := by
  intro h
  have h1 : ∀ (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), False := h.1
  have h2 : ∀ (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), 20 ≤ M.primeFactors.card := h.2
  intro M hM hsq hodd h
  have hcard : 20 ≤ M.primeFactors.card := h2 M hM hsq hodd h
  have hne : M.primeFactors.Nonempty := Finset.card_pos.mp (by have := hcard; omega)
  exact h1 M (M.primeFactors.min' hne) hM hsq hodd hcard (Finset.min'_mem _ _)
    (fun q hq => Finset.min'_le _ _ hq) h
