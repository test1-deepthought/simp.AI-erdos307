
theorem witness_recip_dichotomy (P Q : Finset ℕ)
    (hP0 : 0 < ∑ p ∈ P, (p : ℚ)⁻¹) (hQ0 : 0 < ∑ q ∈ Q, (q : ℚ)⁻¹)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    (1 ≤ ∑ p ∈ P, (p : ℚ)⁻¹ ∧ ∑ q ∈ Q, (q : ℚ)⁻¹ ≤ 1) ∨
      (1 ≤ ∑ q ∈ Q, (q : ℚ)⁻¹ ∧ ∑ p ∈ P, (p : ℚ)⁻¹ ≤ 1) := by
  have key : 1 ≤ ∑ p ∈ P, (p : ℚ)⁻¹ ∨ 1 ≤ ∑ q ∈ Q, (q : ℚ)⁻¹ := by
    by_contra h
    push_neg at h
    obtain ⟨h1, h2⟩ := h
    have hstep : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) < (∑ q ∈ Q, (q : ℚ)⁻¹) := by
      have hh := mul_lt_mul_of_pos_right h1 hQ0
      simpa using hh
    linarith [hprod, h2]
  rcases key with h | h
  · left
    refine ⟨h, ?_⟩
    have hmul : (∑ q ∈ Q, (q : ℚ)⁻¹) ≤ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by
      have hh := mul_le_mul_of_nonneg_right h (le_of_lt hQ0)
      simpa using hh
    linarith [hprod, hmul]
  · right
    refine ⟨h, ?_⟩
    have hmul : (∑ p ∈ P, (p : ℚ)⁻¹) ≤ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by
      have hh := mul_le_mul_of_nonneg_left h (le_of_lt hP0)
      simpa [mul_comm] using hh
    linarith [hprod, hmul]
