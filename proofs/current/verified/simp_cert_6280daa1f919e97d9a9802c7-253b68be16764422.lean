import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_6280daa1f919e97d9a9802c7 : ((∀ (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), 1412 ≤ M.primeFactors.card) ∧ (∀ (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), Even M.primeFactors.card) ∧ (∀ (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) (hcard : M.primeFactors.card = 1412), False)) → (∀ (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), 1414 ≤ M.primeFactors.card) := by
  intro h
  have h1 : ∀ (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), 1412 ≤ M.primeFactors.card := h.1
  have h2 : ∀ (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), Even M.primeFactors.card := h.2.1
  have h3 : ∀ (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) (hcard : M.primeFactors.card = 1412), False := h.2.2
  intro M hM hodd hsq h
  have hge : 1412 ≤ M.primeFactors.card := h1 M hsq hM hodd h
  have hev : Even M.primeFactors.card := h2 M hM hodd hsq h
  by_contra hlt
  have hle : M.primeFactors.card ≤ 1413 := by omega
  have hcard : M.primeFactors.card = 1412 := by
    obtain ⟨k, hk⟩ := hev
    omega
  exact h3 M hM hodd hsq h hcard
