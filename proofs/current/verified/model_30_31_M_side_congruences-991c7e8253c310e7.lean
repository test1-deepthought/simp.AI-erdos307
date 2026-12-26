
theorem model_30_31_M_side_congruences :
    (31 - 30 / 2) % 2 = 0 ∧ (31 - 30 / 3) % 3 = 0 ∧ (31 - 30 / 5) % 5 = 0 ∧
      (30 - 31 / 31) % 31 = 29 := by
  norm_num
