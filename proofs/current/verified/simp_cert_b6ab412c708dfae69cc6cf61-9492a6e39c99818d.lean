import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_b6ab412c708dfae69cc6cf61 : ((∀ (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q), r ≤ 34) ∧ (∀ (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hr34 : r ≤ 34), False)) → (∀ (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p), False) := by
  intro h
  have h1 : ∀ (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q), r ≤ 34 := h.1
  have h2 : ∀ (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hr34 : r ≤ 34), False := h.2
  intro p N hp hp7 hsq hN hderiv
  have hN1 : N ≠ 1 := by omega
  obtain ⟨r0, hr0P, hr0d⟩ := Nat.exists_prime_and_dvd hN1
  have hne : N.primeFactors.Nonempty :=
    ⟨r0, Nat.mem_primeFactors.mpr ⟨hr0P, hr0d, by omega⟩⟩
  set r := N.primeFactors.min' hne with hrdef
  have hr : r ∈ N.primeFactors := Finset.min'_mem _ _
  have hrmin : ∀ q ∈ N.primeFactors, r ≤ q := fun q hq => Finset.min'_le _ q hq
  exact h2 p N r hp hp7 hsq hN hderiv hr hrmin (h1 p N r hp hp7 hsq hN hderiv hr hrmin)
