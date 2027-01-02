import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_39d9600fd233f54076914f10 : ((∀ (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (h : ∑ q ∈ M.primeFactors, M / q = 2 * M - 4), ¬ ((∏ p ∈ M.primeFactors, (M / p + 4)) / M < 1))) → (((∀ M : ℕ, 2 ≤ M → Squarefree M → Odd M → 20 ≤ M.primeFactors.card →
        (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4 →
        (∏ p ∈ M.primeFactors, (M / p + 4)) / M < 1) ↔
      ¬ (∃ M : ℕ, 2 ≤ M ∧ Squarefree M ∧ Odd M ∧ 20 ≤ M.primeFactors.card ∧
        (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4))) := by
  intro h1
  constructor
  · intro hU; rintro ⟨M, hM, hsq, hodd, hcard, hEq⟩
    exact h1 M hM hsq hodd hcard hEq (hU M hM hsq hodd hcard hEq)
  · intro hno M hM hsq hodd hcard hEq
    exact False.elim (hno ⟨M, hM, hsq, hodd, hcard, hEq⟩)
