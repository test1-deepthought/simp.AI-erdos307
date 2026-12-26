
-- witness_recip_bound_two

theorem witness_recip_bound_two (P Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (h2Q : 2 ∈ Q) (hPpos : 0 < ∑ p ∈ P, (p : ℚ)⁻¹)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    (∑ p ∈ P, (p : ℚ)⁻¹) ≤ 2 := by
  have hhalf : ((2 : ℕ) : ℚ)⁻¹ ≤ ∑ q ∈ Q, (q : ℚ)⁻¹ := by
    refine Finset.single_le_sum (s := Q) (f := fun q : ℕ => ((q : ℚ)⁻¹)) ?_ h2Q
    intro x _
    exact inv_nonneg.mpr (Nat.cast_nonneg x)
  have h2eq : ((2 : ℕ) : ℚ)⁻¹ = (1 / 2 : ℚ) := by norm_num
  have hhalf' : (1 / 2 : ℚ) ≤ ∑ q ∈ Q, (q : ℚ)⁻¹ := h2eq ▸ hhalf
  have hmul : (∑ p ∈ P, (p : ℚ)⁻¹) * (1 / 2 : ℚ) ≤ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) :=
    mul_le_mul_of_nonneg_left hhalf' (le_of_lt hPpos)
  rw [hprod] at hmul
  linarith
