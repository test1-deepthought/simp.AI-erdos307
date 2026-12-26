import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_d8d2a5ecbc1405e5a58d2c3f : ((∀ (a b : ℕ) (h : Nat.Coprime a b) (ha : 2 ≤ a) (hb : 2 ≤ b) (hsa : Squarefree a) (hsb : Squarefree b), (∑ p ∈ (a * b).primeFactors, (a * b) / p) = a * (∑ q ∈ b.primeFactors, b / q) + b * (∑ p ∈ a.primeFactors, a / p))) → (∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M), (∑ p ∈ (M * N).primeFactors, (M * N) / p) = M ^ 2 + N ^ 2) := by
  intro h1
  intro M N hM hN hcop hsqM hsqN hMN hNM
  have h := h1 M N hcop hM hN hsqM hsqN
  rw [hMN, hNM] at h
  rw [h]
  ring
