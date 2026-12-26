import Mathlib

theorem one_set_two_set_recip_sum_lt_two (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    (∑ p ∈ P, (p : ℚ)⁻¹) < 2 ∨ (∑ q ∈ Q, (q : ℚ)⁻¹) < 2 := by
  by_contra h
  push_neg at h
  have h1 : (2 : ℚ) ≤ ∑ p ∈ P, (p : ℚ)⁻¹ := h.1
  have h2 : (2 : ℚ) ≤ ∑ q ∈ Q, (q : ℚ)⁻¹ := h.2
  have h3 : (4 : ℚ) ≤ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by nlinarith
  rw [hprod] at h3
  linarith
