theorem not_pow18_le_four_r_add_one (r : ℕ) (hr : 3 ≤ r) : ¬ (r ^ 18 ≤ 4 * r + 1) := by
  intro h
  have h3 : 4 * r + 1 < r ^ 3 := by nlinarith [sq_nonneg (r : ℤ), hr]
  have h15 : 1 ≤ r ^ 15 := Nat.one_le_pow 15 r (by omega)
  have hpow : r ^ 18 = r ^ 3 * r ^ 15 := by
    rw [show (18 : ℕ) = 3 + 15 by norm_num, pow_add]
  nlinarith [hpow, h3, h15]
