import Mathlib

def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

theorem generic_recip_upper_fails :
    ¬ (∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → P.card = 8 →
      (2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 ^ 5 * 11 ^ 4 * 13 ^ 3 * 17 ^ 2 * 19 : ℚ) *
        ((∑ p ∈ P, (p : ℚ)⁻¹) / 8) ^ 8 ≤ 1) := by
  intro h
  have hprime : ∀ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), Nat.Prime p := by decide
  have hcard : ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ).card = 8 := by decide
  have h1 := h ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) hprime hcard
  norm_num at h1
