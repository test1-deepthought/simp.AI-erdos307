theorem two_three_five_seven_inv_sum :
    (∑ p ∈ ({2, 3, 5, 7} : Finset ℕ), (p : ℚ)⁻¹) = 247 / 210 := by
  norm_num [Finset.sum_insert]