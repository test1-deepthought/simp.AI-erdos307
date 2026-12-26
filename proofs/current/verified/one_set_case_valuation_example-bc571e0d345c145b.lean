theorem one_set_case_valuation_example :
    (5 : ℕ) ∣ (5 : ℕ) ∧ ¬ (5 : ℕ) ∣ (6 : ℕ) ∧
    (∑ q ∈ ({2, 3} : Finset ℕ), (q : ℚ)⁻¹) = (5 : ℚ) / 6 := by
  refine ⟨by decide, by decide, ?_⟩
  simp
  norm_num
