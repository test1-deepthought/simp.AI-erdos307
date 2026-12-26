theorem not_cycle_235p_residue_r17_arith : ¬ ((289 : ℕ) * 3709342620 + 120 = 1072030017900 ∧ (289 : ℕ) * 3709342621 + 120 = 1072030018189) := by
  rintro ⟨h1, -⟩
  norm_num at h1
