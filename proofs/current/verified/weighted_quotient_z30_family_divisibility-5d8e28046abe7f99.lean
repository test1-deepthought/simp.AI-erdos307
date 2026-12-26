theorem weighted_quotient_z30_family_divisibility :
    (∑ p ∈ ({2, 3, 5, 7} : Finset ℕ),
      (31 * 7 + 30 - (2 * 3 * 5 * 7) / p) * ((2 * 3 * 5 * 7) / p))
      % (2 * 3 * 5 * 7) = 0 := by
  decide
