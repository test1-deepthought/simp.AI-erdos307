theorem two_three_five_inv_sum :
    (∑ p ∈ ({2, 3, 5} : Finset ℕ), (p : ℚ)⁻¹) = 31 / 30 := by
  norm_num [Finset.sum_insert]