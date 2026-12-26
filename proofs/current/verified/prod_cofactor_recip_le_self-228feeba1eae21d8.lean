
theorem prod_cofactor_recip_le_self (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∏ p ∈ P, (∑ r ∈ P.erase p, (r : ℚ)⁻¹) ≤ (∑ r ∈ P, (r : ℚ)⁻¹) ^ P.card := by
  have hinv : ∀ p ∈ P, (0 : ℚ) ≤ (p : ℚ)⁻¹ := by
    intro p hp
    have hpos : (0 : ℕ) < p := (hP p hp).pos
    exact inv_nonneg.mpr (by exact_mod_cast Nat.zero_le p)
  have hnonneg : ∀ p ∈ P, (0 : ℚ) ≤ ∑ r ∈ P.erase p, (r : ℚ)⁻¹ := by
    intro p hp
    exact Finset.sum_nonneg (fun r _ => hinv r (Finset.mem_of_mem_erase (by assumption)))
  have hle : ∀ p ∈ P, (∑ r ∈ P.erase p, (r : ℚ)⁻¹) ≤ ∑ r ∈ P, (r : ℚ)⁻¹ := by
    intro p hp
    have hsplit := Finset.sum_erase_add P (fun r : ℕ => (r : ℚ)⁻¹) hp
    linarith [hinv p hp]
  have h : ∏ p ∈ P, (∑ r ∈ P.erase p, (r : ℚ)⁻¹) ≤ ∏ _p ∈ P, (∑ r ∈ P, (r : ℚ)⁻¹) :=
    Finset.prod_le_prod₀ (f := fun p => ∑ r ∈ P.erase p, (r : ℚ)⁻¹)
      (g := fun _p => ∑ r ∈ P, (r : ℚ)⁻¹) hnonneg hle
  simpa [Finset.prod_const] using h
