import Mathlib

theorem not_two_element_odd_side_row_three_disc :
    ¬ (∀ q1 q2 : ℕ, q1 = 3 → Nat.Prime q2 → Odd q2 → q2 ≠ 3 →
      q2 ∣ ((q1 + q2) ^ 2 - 4 * (q1 * q2)) - 0 ∧ 0 < (q1 + q2) ^ 2 - 4 * (q1 * q2)) := by
  intro h
  have h5 : Nat.Prime 5 := by decide
  obtain ⟨hdvd, _⟩ := h 3 5 rfl h5 (by decide) (by decide)
  have hval : ((3 + 5 : ℕ) ^ 2 - 4 * (3 * 5)) - 0 = 4 := by decide
  rw [hval] at hdvd
  exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
