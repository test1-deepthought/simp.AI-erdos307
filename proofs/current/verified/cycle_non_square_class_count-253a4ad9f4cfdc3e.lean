theorem cycle_non_square_class_count (a b : ℕ) (ha : Odd a) (hb : Odd b)
    (hm : Nat.ModEq 4 b (a ^ 2)) :
    (a % 4 = 1 ∧ b % 4 = 1) ∨ (a % 4 = 3 ∧ b % 4 = 1) ∨
      (a % 4 = 1 ∧ b % 4 = 3) ∨ (a % 4 = 3 ∧ b % 4 = 1) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  have hsq : a ^ 2 % 4 = 1 := by
    have : a ^ 2 = 4 * (k * k + k) + 1 := by rw [hk]; ring
    omega
  have hb4 : b % 4 = 1 := by
    unfold Nat.ModEq at hm
    omega
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases ha4 with h | h
  · exact Or.inl ⟨h, hb4⟩
  · exact Or.inr (Or.inl ⟨h, hb4⟩)
