import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_b203f0c56d303d0413cbc754 : ((∀ (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), r ^ 19 ≤ M / r ∧ r ∣ M / r + 4 ∧ r ^ 18 ≤ 4 * r + 1) ∧ (∀ (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), ¬ (r ^ 19 ≤ M / r ∧ r ∣ M / r + 4 ∧ r ^ 18 ≤ 4 * r + 1)) ∧ (∀ (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), 20 ≤ M.primeFactors.card)) → (∀ (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), False) := by
  intro h
  have h1 : ∀ (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), r ^ 19 ≤ M / r ∧ r ∣ M / r + 4 ∧ r ^ 18 ≤ 4 * r + 1 := h.1
  have h2 : ∀ (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), ¬ (r ^ 19 ≤ M / r ∧ r ∣ M / r + 4 ∧ r ^ 18 ≤ 4 * r + 1) := h.2.1
  have h3 : ∀ (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), 20 ≤ M.primeFactors.card := h.2.2
  intro M hM hsq hodd h
  have hcard : 20 ≤ M.primeFactors.card := h3 M hM hsq hodd h
  have hne : M.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hr, hrmin⟩ := Finset.exists_min_image M.primeFactors id hne
  exact (h2 M r hM hsq hodd hcard hr hrmin h) (h1 M r hM hsq hodd hcard hr hrmin h)
