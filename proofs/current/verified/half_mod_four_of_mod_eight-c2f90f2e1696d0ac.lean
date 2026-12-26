theorem half_mod_four_of_mod_eight (a b : ℕ) (ha : 2 ∣ a) (hb : 2 ∣ b)
    (h : Nat.ModEq 8 a b) : Nat.ModEq 4 (a / 2) (b / 2) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have hmod : (2 * x) % 8 = (2 * y) % 8 := h
  have hx : (2 * x) / 2 = x := by omega
  have hy : (2 * y) / 2 = y := by omega
  rw [hx, hy]
  show x % 4 = y % 4
  omega
