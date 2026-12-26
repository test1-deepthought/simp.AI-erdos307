theorem pow18_gt_four_r_add_one (r : ℕ) (hr : 3 ≤ r) : 4 * r + 1 < r ^ 18 := by
  have h1 : 4 * r + 1 < r ^ 3 := by nlinarith [sq_nonneg (r : ℤ), hr]
  have h2 : 1 ≤ r ^ 15 := Nat.one_le_pow 15 r (by omega)
  have h3 : r ^ 3 ≤ r ^ 18 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : r ^ 18 = r ^ 3 * r ^ 15 := by
    rw [show (18 : ℕ) = 3 + 15 by norm_num, pow_add]
  omega
