import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_2f6fc2d044a8ad0ae37fad6a : ((∀ (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P) (hrQ : r ∈ Q) (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1) ∧ (∀ (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P) (hrQ : r ∉ Q) (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r) (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1), ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M) ∧ (¬ (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M)) ∧ (((∀ (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P) (hrQ : r ∉ Q) (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1)) → (∀ (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrQ : r ∈ Q) (hrP : r ∉ P) (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1))) → (∀ (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hr : ∃ r, (r ∈ P ∨ r ∈ Q) ∧ ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1) := by
  intro h
  have h1 : ∀ (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P) (hrQ : r ∈ Q) (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1 := h.1
  have h2 : ∀ (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P) (hrQ : r ∉ Q) (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r) (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1), ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M := h.2.1
  have h3 : ¬ (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M) := h.2.2.1
  have h4 : ((∀ (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P) (hrQ : r ∉ Q) (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1)) → (∀ (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrQ : r ∈ Q) (hrP : r ∉ P) (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1) := h.2.2.2
  intro P Q hP hQ hr hprod
  obtain ⟨r, htor, hmax⟩ := hr
  have hmaxP : ∀ s ∈ P, s ≤ r := fun s hs => hmax s (Or.inl hs)
  have hmaxQ : ∀ s ∈ Q, s ≤ r := fun s hs => hmax s (Or.inr hs)
  have key : ∀ (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P) (hrQ : r ∉ Q) (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r), (∑ p ∈ P, (p:ℚ)⁻¹) * (∑ q ∈ Q, (q:ℚ)⁻¹) ≠ 1 := by
    intro P Q r hP hQ hrP hrQ hmaxP hmaxQ hp
    exact absurd (h2 P Q r hP hQ hrP hrQ hmaxP hmaxQ hp) h3
  by_cases hrP : r ∈ P
  · by_cases hrQ : r ∈ Q
    · exact h1 P Q r hP hQ hrP hrQ hmaxP hmaxQ hprod
    · exact key P Q r hP hQ hrP hrQ hmaxP hmaxQ hprod
  · have hrQ : r ∈ Q := htor.resolve_left hrP
    exact (h4 key) P Q r hP hQ hrQ hrP hmaxP hmaxQ hprod
