import Mathlib

def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

theorem odd_235p (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) : Odd (31 * p + 30) := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hpodd
  exact ⟨31 * k + 30, by omega⟩
