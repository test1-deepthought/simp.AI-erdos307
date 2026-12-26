
theorem erdos307_of_prime_set_reciprocal_sum_one (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (h : ∑ p ∈ P, (p : ℚ)⁻¹ = 1) :
    ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧
      (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 := by
  exact ⟨P, P, hP, hP, by rw [h, one_mul]⟩
