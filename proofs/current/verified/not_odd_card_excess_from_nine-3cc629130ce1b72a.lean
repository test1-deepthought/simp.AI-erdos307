import Mathlib

theorem not_odd_card_excess_from_nine :
    ¬ (∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ≠ 2) → 9 ≤ S.card →
        Odd S.card → (1 : ℚ) < ∑ p ∈ S, (p : ℚ)⁻¹) := by
  intro h
  let S : Finset ℕ := {101, 103, 107, 109, 113, 127, 131, 137, 139}
  have hS : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 := by
    intro p hp
    fin_cases hp <;> decide
  have hcard : 9 ≤ S.card := by decide
  have hodd : Odd S.card := by decide
  have hgt := h S hS hcard hodd
  have hcard9 : S.card = 9 := by decide
  have hterm : ∀ p ∈ S, (p : ℚ)⁻¹ ≤ (101 : ℚ)⁻¹ := by
    intro p hp
    have hge : (101 : ℕ) ≤ p := by
      fin_cases hp <;> norm_num
    have hgeQ : (101 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hge
    have hpos : (0 : ℚ) < 101 := by norm_num
    have := one_div_le_one_div_of_le hpos hgeQ
    simpa [one_div] using this
  have hle : ∑ p ∈ S, (p : ℚ)⁻¹ ≤ 9 * (101 : ℚ)⁻¹ := by
    calc ∑ p ∈ S, (p : ℚ)⁻¹ ≤ ∑ p ∈ S, ((101 : ℚ)⁻¹) :=
          Finset.sum_le_sum hterm
      _ = (S.card : ℚ) * (101 : ℚ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 9 * (101 : ℚ)⁻¹ := by rw [hcard9]; norm_num
  have hlt : (9 * (101 : ℚ)⁻¹) < 1 := by norm_num
  linarith
