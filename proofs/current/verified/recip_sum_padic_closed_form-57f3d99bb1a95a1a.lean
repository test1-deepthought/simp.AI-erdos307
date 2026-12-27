theorem recip_sum_padic_closed_form (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (r : ℕ)
    (hr : Nat.Prime r) (hrP : r ∈ P) :
    (∑ p ∈ P, (p : ℚ)⁻¹) = ((∑ p ∈ P, ∏ q ∈ P.erase p, (q : ℚ)) / (∏ q ∈ P, (q : ℚ))) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
  have hC : (∏ q ∈ P.erase p, (q : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro q hq
    exact_mod_cast (hP q (Finset.mem_of_mem_erase hq)).ne_zero
  rw [← Finset.mul_prod_erase P (fun q : ℕ => (q : ℚ)) hp]
  field_simp
