import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_16166707d72053e947b50fb5 : ((∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M), (∑ p ∈ (M * N).primeFactors, ((p : ℚ))⁻¹) = ((M : ℚ) ^ 2 + (N : ℚ) ^ 2) / ((M : ℚ) * (N : ℚ))) ∧ (∀ (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M), (∑ p ∈ M.primeFactors, M / p) ≠ M)) → (∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M), (2 : ℚ) < ∑ p ∈ (M * N).primeFactors, (p : ℚ)⁻¹) := by
  intro h
  have h1 : ∀ (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M), (∑ p ∈ (M * N).primeFactors, ((p : ℚ))⁻¹) = ((M : ℚ) ^ 2 + (N : ℚ) ^ 2) / ((M : ℚ) * (N : ℚ)) := h.1
  have h2 : ∀ (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M), (∑ p ∈ M.primeFactors, M / p) ≠ M := h.2
  intro M N hM hN hcop hsqM hsqN hMN hNM
  rw [h1 M N hM hN hcop hsqM hsqN hMN hNM]
  have hMq : (0:ℚ) < (M:ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hNq : (0:ℚ) < (N:ℚ) := by exact_mod_cast (by omega : 0 < N)
  have hpos : (0:ℚ) < (M:ℚ) * (N:ℚ) := mul_pos hMq hNq
  have hneq : (M:ℚ) ≠ (N:ℚ) := by
    intro h
    have hMN' : M = N := by exact_mod_cast h
    subst hMN'
    exact h2 M hM hsqM hMN
  have hne' : ((M:ℚ) - (N:ℚ)) ≠ 0 := sub_ne_zero.mpr hneq
  have hsq := mul_self_pos.mpr hne'
  have key : (2:ℚ) * ((M:ℚ) * (N:ℚ)) < ((M:ℚ)^2 + (N:ℚ)^2) := by nlinarith [hsq]
  exact (lt_div_iff₀ hpos).mpr key
