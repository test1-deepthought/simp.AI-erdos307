
theorem witness_swap_product_lt_one (P Q : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ0 : 0 < ∑ q ∈ Q, (q : ℚ)⁻¹) (hrP : r ∈ P)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    (∑ p ∈ P, (p : ℚ)⁻¹ - 1 / (r : ℚ)) * (∑ q ∈ Q, (q : ℚ)⁻¹)
        = 1 - (∑ q ∈ Q, (q : ℚ)⁻¹) / (r : ℚ) ∧
      (∑ p ∈ P, (p : ℚ)⁻¹ - 1 / (r : ℚ)) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1 := by
  have hrpos : (0 : ℚ) < (r : ℚ) := by
    have h := (hP r hrP).pos
    exact_mod_cast h
  have hpos : 0 < (∑ q ∈ Q, (q : ℚ)⁻¹) / (r : ℚ) := div_pos hQ0 hrpos
  have heq : (∑ p ∈ P, (p : ℚ)⁻¹ - 1 / (r : ℚ)) * (∑ q ∈ Q, (q : ℚ)⁻¹)
      = 1 - (∑ q ∈ Q, (q : ℚ)⁻¹) / (r : ℚ) := by
    have h1 : (∑ p ∈ P, (p : ℚ)⁻¹ - 1 / (r : ℚ)) * (∑ q ∈ Q, (q : ℚ)⁻¹)
        = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)
          - (1 / (r : ℚ)) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by ring
    rw [h1, hprod]
    ring
  constructor
  · exact heq
  · rw [heq]
    intro h
    linarith [hpos]
