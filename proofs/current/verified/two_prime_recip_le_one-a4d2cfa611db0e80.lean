theorem two_prime_recip_le_one (q r : ℕ) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hqr : q ≠ r) : (q : ℚ)⁻¹ + (r : ℚ)⁻¹ ≤ 1 := by
  have hq2 : 2 ≤ q := hq.two_le
  have hr2 : 2 ≤ r := hr.two_le
  rcases lt_or_gt_of_ne hqr with hlt | hgt
  · have hr3 : 3 ≤ r := by omega
    have h1 : ((q : ℚ))⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq2)
    have h2 : ((r : ℚ))⁻¹ ≤ 1 / 3 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr3)
    linarith
  · have hq3 : 3 ≤ q := by omega
    have h1 : ((r : ℚ))⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr2)
    have h2 : ((q : ℚ))⁻¹ ≤ 1 / 3 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq3)
    linarith
