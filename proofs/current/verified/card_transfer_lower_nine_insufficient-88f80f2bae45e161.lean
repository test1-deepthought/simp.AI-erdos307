import Mathlib

theorem card_transfer_lower_nine_insufficient : ¬ (∀ a b : ℕ, 9 ≤ a → 17 ≤ a + b → 8 ≤ b) := by
  intro h
  have h1 : 8 ≤ (7 : ℕ) := h 100 7 (by norm_num) (by norm_num)
  omega
