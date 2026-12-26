import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_5ff2e299f5d8d11cb88ffa65 : ((∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2), False) ∧ (∀ M N : ℕ, 2 ≤ M → 2 ≤ N → Nat.Coprime M N → Squarefree M → Squarefree N → (∑ p ∈ M.primeFactors, M / p) = N → (∑ q ∈ N.primeFactors, N / q) = M → N.primeFactors.card = 2 → ∀ q ∈ N.primeFactors, q = 2 → False)) → (∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2), False) := by
  intro h
  have h1 : ∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2), False := h.1
  have h2 : ∀ M N : ℕ, 2 ≤ M → 2 ≤ N → Nat.Coprime M N → Squarefree M → Squarefree N → (∑ p ∈ M.primeFactors, M / p) = N → (∑ q ∈ N.primeFactors, N / q) = M → N.primeFactors.card = 2 → ∀ q ∈ N.primeFactors, q = 2 → False := h.2
  intro M N hM hN hcop hsqM hsqN hMN hNM hcardN
  exact h1 M N hM hN hcop hsqM hsqN hMN hNM hcardN
