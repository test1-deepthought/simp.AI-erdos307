
theorem not_complementary_cofactor_dvd_fails :
    ¬ ((31 - 30 / 2) % 15 = 1 ∧ (31 - 30 / 3) % 10 = 2 ∧ (31 - 30 / 5) % 6 = 1) := by
  norm_num
