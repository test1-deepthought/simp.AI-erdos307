theorem excess_five_prime_family_recip_numeric :
    (1 : ℚ) < 1 / 2 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 ∧
    (1 : ℚ) < 1 / 2 + 1 / 3 + 1 / 7 + 1 / 11 ∧
    (1 : ℚ) < 1 / 2 + 1 / 3 + 1 / 5 + 1 / 17 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩
