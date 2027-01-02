theorem two_side_recip_le_prime_envelope (A B : Finset ℕ) (hdisj : Disjoint A B)
    (hA : ∀ r ∈ A, Nat.Prime r) (hB : ∀ r ∈ B, Nat.Prime r) (p : ℕ)
    (hlt : ∀ r ∈ A ∪ B, r < p) :
    (∑ r ∈ A, (r : ℚ)⁻¹) + (∑ r ∈ B, (r : ℚ)⁻¹)
      ≤ ∑ r ∈ (Finset.range p).filter Nat.Prime, (r : ℚ)⁻¹ := by
  rw [← Finset.sum_union hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hlt r hr, ?_⟩
    rcases Finset.mem_union.mp hr with h | h
    · exact hA r h
    · exact hB r h
  · intro r _ _
    positivity
