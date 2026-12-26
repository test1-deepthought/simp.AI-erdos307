theorem recip_envelope_corner_five_twentyfive_gt_one : (1 : ℚ) < (∑ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (p : ℚ)⁻¹) * (∑ p ∈ ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107} : Finset ℕ), (p : ℚ)⁻¹) := by
  norm_num [Finset.sum_insert, Finset.sum_singleton]
