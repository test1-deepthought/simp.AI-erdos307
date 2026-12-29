import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_5e2cd4f782705e9028a7bfbf : ((∀ (h_upper : ∀ (p N r : ℕ), Nat.Prime p → 7 ≤ p → Squarefree N → N = 31 * p + 30 → (∑ q ∈ N.primeFactors, N / q) = 30 * p → r ∈ N.primeFactors → (∀ q ∈ N.primeFactors, r ≤ q) → r ≤ 34) (h_small : ∀ (p N r : ℕ), Nat.Prime p → 7 ≤ p → Squarefree N → N = 31 * p + 30 → (∑ q ∈ N.primeFactors, N / q) = 30 * p → r ∈ N.primeFactors → (∀ q ∈ N.primeFactors, r ≤ q) → r ≤ 34 → False) (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p), False) ∧ (∀ (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q), r ≤ 34) ∧ (∀ (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hr34 : r ≤ 34), False)) → (∀ (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p), False) := by
  intro h
  have h1 : ∀ (h_upper : ∀ (p N r : ℕ), Nat.Prime p → 7 ≤ p → Squarefree N → N = 31 * p + 30 → (∑ q ∈ N.primeFactors, N / q) = 30 * p → r ∈ N.primeFactors → (∀ q ∈ N.primeFactors, r ≤ q) → r ≤ 34) (h_small : ∀ (p N r : ℕ), Nat.Prime p → 7 ≤ p → Squarefree N → N = 31 * p + 30 → (∑ q ∈ N.primeFactors, N / q) = 30 * p → r ∈ N.primeFactors → (∀ q ∈ N.primeFactors, r ≤ q) → r ≤ 34 → False) (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p), False := h.1
  have h2 : ∀ (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q), r ≤ 34 := h.2.1
  have h3 : ∀ (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hr34 : r ≤ 34), False := h.2.2
  intro p N hp hp7 hsq hN hd
  exact h1 (fun p N r hp hp7 hsq hN hd hr hmin => h2 p N r hp hp7 hsq hN hd hr hmin) (fun p N r hp hp7 hsq hN hd hr hmin hr34 => h3 p N r hp hp7 hsq hN hd hr hmin hr34) p N hp hp7 hsq hN hd
