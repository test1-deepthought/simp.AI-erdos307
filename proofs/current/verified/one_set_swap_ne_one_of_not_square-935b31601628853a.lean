import Mathlib

-- simp.AI include begin: witness_swap_disc_square sha256=d8ecb19a7759207331bb16ad957132ec68774371a72857ba290ba480505a0f77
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

theorem witness_swap_disc_square (P Q : Finset ℕ) (r : ℕ)
    (hQ0 : 0 < ∑ q ∈ Q, (q : ℚ)⁻¹) (hr : (0 : ℚ) < (r : ℚ))
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hswap : (∑ p ∈ P, (p : ℚ)⁻¹ - 1 / (r : ℚ)) * (∑ q ∈ Q, (q : ℚ)⁻¹ + 1 / 2) = 1) :
    ∃ m : ℕ, 1 + 8 * r = m ^ 2 := by
  have hq := witness_swap_quadratic P Q r hQ0 hr hprod hswap
  have hx : (2 * (r : ℚ) * (∑ p ∈ P, (p : ℚ)⁻¹) - 1) ^ 2 = ((1 + 8 * r : ℕ) : ℚ) := by
    push_cast
    nlinarith [hq]
  have hsq : IsSquare (((1 + 8 * r : ℕ)) : ℚ) := by
    rw [isSquare_iff_exists_sq]
    exact ⟨_, hx.symm⟩
  have hsqN : IsSquare (1 + 8 * r) := Rat.isSquare_natCast_iff.mp hsq
  obtain ⟨m, hm⟩ := (isSquare_iff_exists_sq (1 + 8 * r)).1 hsqN
  exact ⟨m, hm⟩
-- simp.AI include end: witness_swap_disc_square

theorem one_set_swap_ne_one_of_not_square (P Q : Finset ℕ) (r : ℕ)
    (hQ0 : 0 < ∑ q ∈ Q, (q : ℚ)⁻¹) (hr : (0 : ℚ) < (r : ℚ))
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hns : ∀ m : ℕ, 1 + 8 * r ≠ m ^ 2) :
    (∑ p ∈ P, (p : ℚ)⁻¹ - 1 / (r : ℚ)) * (∑ q ∈ Q, (q : ℚ)⁻¹ + 1 / 2) ≠ 1 := by
  intro hswap
  obtain ⟨m, hm⟩ := witness_swap_disc_square P Q r hQ0 hr hprod hswap
  exact hns m hm
