import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_bfcc7c04728a5ad2f1fcb07b : ((∀ (m q1 q2 : ℕ) (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)), 5 * m ≤ 2 * (∑ r ∈ m.primeFactors, m / r) + 9) ∧ (∀ (m : ℕ) (hm : 2 ≤ m) (hcard : 9 ≤ m.primeFactors.card), (∑ p ∈ m.primeFactors, (p : ℚ)⁻¹) ≤ 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 + 1 / 29) ∧ (∀ (m : ℕ) (hodd : Odd m) (hsq : Squarefree m) (hk : 9 ≤ m.primeFactors.card), 3 ^ 9 ≤ m) ∧ (∀ (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M), ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M)) → (∀ (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) (hk : 9 ≤ m.primeFactors.card), False) := by
  intro h
  have h1 : ∀ (m q1 q2 : ℕ) (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)), 5 * m ≤ 2 * (∑ r ∈ m.primeFactors, m / r) + 9 := h.1
  have h2 : ∀ (m : ℕ) (hm : 2 ≤ m) (hcard : 9 ≤ m.primeFactors.card), (∑ p ∈ m.primeFactors, (p : ℚ)⁻¹) ≤ 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 + 1 / 29 := h.2.1
  have h3 : ∀ (m : ℕ) (hodd : Odd m) (hsq : Squarefree m) (hk : 9 ≤ m.primeFactors.card), 3 ^ 9 ≤ m := h.2.2.1
  have h4 : ∀ (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M), ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := h.2.2.2
  intros m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit hk
  have hl := h1 m q1 q2 hm hq1 hq2 hodd1 hodd2 hne hMfac hsplit
  have he := h2 m hm hk
  have hmod : (m + 2 * ∑ r ∈ m.primeFactors, m / r) % 2 = 1 := by
    rw [← hsplit]
    exact Nat.odd_iff.mp (hodd1.mul hodd2)
  have hoddm : Odd m := by
    rw [Nat.odd_iff]
    omega
  have hlow := h3 m hoddm hsqm hk
  have hS := h4 m hm hsqm
  have hlq : (5 : ℚ) * (m : ℚ) ≤ 2 * (∑ x ∈ m.primeFactors, ((m / x : ℕ) : ℚ)) + 9 := by exact_mod_cast hl
  have hT : (∑ x ∈ m.primeFactors, ((m / x : ℕ) : ℚ)) = (m : ℚ) * (∑ p ∈ m.primeFactors, (p : ℚ)⁻¹) := by
    rw [hS]
    push_cast
    field_simp
  have hlowq : (19683 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hlow
  nlinarith
