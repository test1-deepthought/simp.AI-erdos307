theorem odd_770q (q N : ℕ) (hq : Nat.Prime q) (hq13 : 13 ≤ q)
    (hN : N = 719 * q + 770) : Odd N := by
  have hqne : q ≠ 2 := by
    rintro rfl
    exact absurd hq13 (by norm_num)
  have hqodd : Odd q := hq.odd_of_ne_two hqne
  obtain ⟨k, hk⟩ := hqodd
  refine ⟨719 * k + 744, ?_⟩
  rw [hN, hk]
  ring
