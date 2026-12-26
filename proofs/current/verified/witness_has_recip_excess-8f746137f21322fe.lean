
theorem witness_has_recip_excess (P Q : Finset ℕ)
    (hP0 : 0 < ∑ p ∈ P, (p : ℚ)⁻¹) (hQ0 : 0 < ∑ q ∈ Q, (q : ℚ)⁻¹)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    1 ≤ ∑ p ∈ P, (p : ℚ)⁻¹ ∨ 1 ≤ ∑ q ∈ Q, (q : ℚ)⁻¹ := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  have hstep : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) < (∑ q ∈ Q, (q : ℚ)⁻¹) := by
    have h := mul_lt_mul_of_pos_right h1 hQ0
    simpa using h
  linarith [hprod, h2]
