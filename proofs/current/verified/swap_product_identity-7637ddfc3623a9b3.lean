
-- swap_product_identity

theorem swap_product_identity (a b : ℚ) (r : ℕ) (hr : 0 < r) (hprod : a * b = 1) :
    (a - 1 / (r : ℚ)) * (b + 1 / 2) = 1 + (a - 1 / (r : ℚ)) / 2 - b / (r : ℚ) := by
  have hrne : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hrne]
  linear_combination (2 * (r : ℚ)) * hprod
