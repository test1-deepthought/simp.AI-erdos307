
theorem witness_swap_quadratic (P Q : Finset ℕ) (r : ℕ)
    (hQ0 : 0 < ∑ q ∈ Q, (q : ℚ)⁻¹) (hr : (0 : ℚ) < (r : ℚ))
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hswap : (∑ p ∈ P, (p : ℚ)⁻¹ - 1 / (r : ℚ)) * (∑ q ∈ Q, (q : ℚ)⁻¹ + 1 / 2) = 1) :
    (r : ℚ) * (∑ p ∈ P, (p : ℚ)⁻¹) ^ 2 - (∑ p ∈ P, (p : ℚ)⁻¹) - 2 = 0 := by
  set A := ∑ p ∈ P, (p : ℚ)⁻¹
  set B := ∑ q ∈ Q, (q : ℚ)⁻¹
  have hA0 : A ≠ 0 := by
    intro h
    rw [h] at hprod
    simp at hprod
  have hB : B = 1 / A := by
    field_simp
    linarith [hprod]
  rw [hB] at hswap
  have hr0 : (r : ℚ) ≠ 0 := ne_of_gt hr
  field_simp at hswap
  field_simp
  nlinarith [hswap]
