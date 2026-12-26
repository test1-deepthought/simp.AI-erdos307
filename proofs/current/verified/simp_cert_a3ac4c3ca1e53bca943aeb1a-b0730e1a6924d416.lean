import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_a3ac4c3ca1e53bca943aeb1a : ((∀ (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p), (N.primeFactors.card : ℤ) * (N : ℤ) = 2 * (∑ q ∈ N.primeFactors, q) * (30 : ℤ) * p - (30 * p : ℤ) ^ 2 ∧ 56 * p ≤ ∑ q ∈ N.primeFactors, q ∧ 16 ≤ N.primeFactors.card ∧ 1072030018374 ≤ p) ∧ (∀ (N : ℕ) (hN : 2 ≤ N), 2 ^ N.primeFactors.card ≤ N)) → (∀ (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p), False) := by
  intro h
  have h1 : ∀ (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p), (N.primeFactors.card : ℤ) * (N : ℤ) = 2 * (∑ q ∈ N.primeFactors, q) * (30 : ℤ) * p - (30 * p : ℤ) ^ 2 ∧ 56 * p ≤ ∑ q ∈ N.primeFactors, q ∧ 16 ≤ N.primeFactors.card ∧ 1072030018374 ≤ p := h.1
  have h2 : ∀ (N : ℕ) (hN : 2 ≤ N), 2 ^ N.primeFactors.card ≤ N := h.2
  intro p N hp hp7 hsq hN hderiv
  obtain ⟨hid, hσ, hω16, hpfloor⟩ := h1 p N hp hp7 hsq hN hderiv
  have hcard := h2 N (by omega)
  have hpowle : ∀ k : ℕ, k ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hpos : (0 : ℕ) < 2 ^ k := pow_pos (by norm_num) k
      omega
  have hcardle : N.primeFactors.card ≤ N := le_trans (hpowle _) hcard
  have hle : (N.primeFactors.card : ℤ) * (N : ℤ) ≤ (N : ℤ) * (N : ℤ) := by
    have h1' : (N.primeFactors.card : ℤ) ≤ (N : ℤ) := by exact_mod_cast hcardle
    have hN0 : (0 : ℤ) ≤ (N : ℤ) := by exact_mod_cast Nat.zero_le N
    nlinarith
  have hσ' : (56 : ℤ) * p ≤ ((∑ q ∈ N.primeFactors, q : ℕ) : ℤ) := by exact_mod_cast hσ
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hNle : (N : ℤ) = 31 * p + 30 := by exact_mod_cast hN
  have hp22 : (2 : ℤ) * p ≤ p * p := by nlinarith [hp2]
  nlinarith [hid, hle, hσ', hp2, hp22, hNle]
