theorem recipsum_le_card (S : Finset ℕ) (h2 : ∀ q ∈ S, 2 ≤ q) :
    ∑ q ∈ S, (q : ℚ)⁻¹ ≤ (S.card : ℚ) := by
  have h1 : ∀ q ∈ S, (q : ℚ)⁻¹ ≤ 1 := by
    intro q hq
    have hqpos : (0 : ℚ) < (q : ℚ) := by
      have hq2 : 2 ≤ q := h2 q hq
      exact_mod_cast (by omega : 0 < q)
    have hq1 : (1 : ℚ) ≤ (q : ℚ) := by
      have hq2 : 2 ≤ q := h2 q hq
      exact_mod_cast (by omega : 1 ≤ q)
    have hmul := mul_le_mul_of_nonneg_right hq1 (inv_nonneg.mpr hqpos.le)
    rw [one_mul, mul_inv_cancel₀ hqpos.ne'] at hmul
    exact hmul
  calc ∑ q ∈ S, (q : ℚ)⁻¹ ≤ ∑ q ∈ S, (1 : ℚ) := Finset.sum_le_sum (fun q hq => h1 q hq)
    _ = (S.card : ℚ) := by simp
