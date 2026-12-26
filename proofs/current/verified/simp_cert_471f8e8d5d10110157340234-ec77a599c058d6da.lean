import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_471f8e8d5d10110157340234 : ((∀ (h : ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1), ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M) ∧ (∀ M N : ℕ, 2 ≤ M → 2 ≤ N → Nat.Coprime M N → Squarefree M → Squarefree N → (∑ p ∈ M.primeFactors, M / p) = N → (∑ q ∈ N.primeFactors, N / q) = M → False)) → (¬ Erdos307) := by
  intro h
  have h1 : ∀ (h : ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1), ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M := h.1
  have h2 : ∀ M N : ℕ, 2 ≤ M → 2 ≤ N → Nat.Coprime M N → Squarefree M → Squarefree N → (∑ p ∈ M.primeFactors, M / p) = N → (∑ q ∈ N.primeFactors, N / q) = M → False := h.2
  intro h; rcases h1 h with ⟨M, N, a1, a2, a3, a4, a5, a6, a7⟩; exact h2 M N a1 a2 a3 a4 a5 a6 a7
