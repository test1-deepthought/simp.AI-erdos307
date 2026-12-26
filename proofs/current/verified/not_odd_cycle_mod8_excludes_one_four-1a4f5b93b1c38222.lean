import Mathlib

theorem not_odd_cycle_mod8_excludes_one_four :
    ¬ (∀ a b : ℕ, (a % 8 = 3 ∨ a % 8 = 5) → (b % 8 = 3 ∨ b % 8 = 5) → (a * b) % 8 = 1) := by
  intro h
  have h35 := h 3 5 (by decide) (by decide)
  exact absurd h35 (by decide)
