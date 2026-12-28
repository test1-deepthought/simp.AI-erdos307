import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_6939ccb4f693461872271a13 : ((∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2), (M.primeFactors.card ≤ 15) ∨ (16 ≤ M.primeFactors.card ∧ (2 ∣ M ∨ ¬ 2 ∣ M))) ∧ (∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2) (hcardM : M.primeFactors.card ≤ 15), False) ∧ (∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hMsq : Squarefree M) (hNsq : Squarefree N) (hcop : Nat.Coprime M N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcard : 8 ≤ M.primeFactors.card), 2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 ^ 5 * 11 ^ 4 * 13 ^ 3 * 17 ^ 2 * 19 * ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) / 8) ^ 8 ≤ 1) ∧ (∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2), (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)) → (∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2), False) := by
  intro h
  have h1 : ∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2), (M.primeFactors.card ≤ 15) ∨ (16 ≤ M.primeFactors.card ∧ (2 ∣ M ∨ ¬ 2 ∣ M)) := h.1
  have h2 : ∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2) (hcardM : M.primeFactors.card ≤ 15), False := h.2.1
  have h3 : ∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hMsq : Squarefree M) (hNsq : Squarefree N) (hcop : Nat.Coprime M N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcard : 8 ≤ M.primeFactors.card), 2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 ^ 5 * 11 ^ 4 * 13 ^ 3 * 17 ^ 2 * 19 * ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) / 8) ^ 8 ≤ 1 := h.2.2.1
  have h4 : ∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2), (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := h.2.2.2
  intro M N hM hN hcop hsqM hsqN hMN hNM hcardN
  rcases h1 M N hM hN hcop hsqM hsqN hMN hNM hcardN with hle15 | ⟨h16, _⟩
  · exact h2 M N hM hN hcop hsqM hsqN hMN hNM hcardN hle15
  · have h8 : 8 ≤ M.primeFactors.card := by omega
    have hb := h3 M N hM hN hsqM hsqN hcop hMN hNM h8
    have hs := h4 M N hM hN hsqM hsqN hMN hNM hcardN
    set S : ℚ := ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ with hSdef
    have hS1 : (1 : ℚ) < S := hs
    have h18 : (1 : ℚ) / 8 < S / 8 := by linarith
    have hpow : ((1 : ℚ) / 8) ^ 8 < (S / 8) ^ 8 := by
      apply pow_lt_pow_left₀ h18 (by norm_num) (by norm_num)
    have hP : (2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 ^ 5 * 11 ^ 4 * 13 ^ 3 * 17 ^ 2 * 19 : ℚ) * ((1 : ℚ) / 8) ^ 8 > 1 := by norm_num
    have hmul : (2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 ^ 5 * 11 ^ 4 * 13 ^ 3 * 17 ^ 2 * 19 : ℚ) * ((1 : ℚ) / 8) ^ 8 < (2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 ^ 5 * 11 ^ 4 * 13 ^ 3 * 17 ^ 2 * 19 : ℚ) * (S / 8) ^ 8 := by
      apply mul_lt_mul_of_pos_left hpow (by norm_num)
    linarith [hb, hP, hmul]
