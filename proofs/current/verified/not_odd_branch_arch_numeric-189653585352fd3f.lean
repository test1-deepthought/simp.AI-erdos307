theorem pf_223092870 : (223092870 : ℕ).primeFactors = {2, 3, 5, 7, 11, 13, 17, 19, 23} := by
  norm_num [Nat.primeFactors]

theorem cef_witness (m : ℕ) (hm : m = 223092870) : 2 ≤ m ∧ 9 ≤ m.primeFactors.card ∧ (1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 + 1 / 29 : ℚ) < ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ := by
  subst m
  rw [pf_223092870]
  norm_num

theorem not_odd_branch_arch_numeric : ¬ (∀ m : ℕ, 2 ≤ m → 9 ≤ m.primeFactors.card → (∑ p ∈ m.primeFactors, (p : ℚ)⁻¹) ≤ 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 + 1 / 29) := by
  intro h
  obtain ⟨hm, hcard, hgt⟩ := cef_witness 223092870 rfl
  have hle := h 223092870 hm hcard
  linarith
