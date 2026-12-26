import Mathlib

theorem not_recip_sum_lt_one_of_card_le_four :
    ¬ (∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) → P.card ≤ 4 →
        ∑ p ∈ P, (p : ℚ)⁻¹ < 1) := by
  intro h
  have hp : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hcard : ({2, 3, 5, 7} : Finset ℕ).card ≤ 4 := by decide
  have hlt := h {2, 3, 5, 7} hp hcard
  have hsum : ∑ p ∈ ({2, 3, 5, 7} : Finset ℕ), (p : ℚ)⁻¹ = 247 / 210 := by
    norm_num [Finset.sum_insert, Finset.mem_insert]
  rw [hsum] at hlt
  norm_num at hlt
