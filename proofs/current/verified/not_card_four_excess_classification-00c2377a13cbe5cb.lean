import Mathlib

theorem not_card_four_excess_classification : ¬ (∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) → P.card = 4 → 1 < ∑ p ∈ P, (p : ℚ)⁻¹ → (∃ q : ℕ, Nat.Prime q ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 11 ∧ P = {2, 3, 5, q}) ∨ (∃ q : ℕ, Nat.Prime q ∧ q ≠ 11 ∧ P = {2, 3, 7, q}) ∨ P = {2, 3, 11, 13}) := by
  intro H
  have hP4 : ∀ p ∈ ({2, 3, 7, 11} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hcard4 : ({2, 3, 7, 11} : Finset ℕ).card = 4 := by decide
  have hsum4 : (1 : ℚ) < ∑ p ∈ ({2, 3, 7, 11} : Finset ℕ), (p : ℚ)⁻¹ := by
    rw [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 7, 11} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({7, 11} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({11} : Finset ℕ)),
      Finset.sum_singleton]
    norm_num
  rcases H {2, 3, 7, 11} hP4 hcard4 hsum4 with ⟨q, hq, h5, h7, h11, hEq⟩ | ⟨q, hq, h11, hEq⟩ | hEq
  · have hmem : (5 : ℕ) ∈ ({2, 3, 7, 11} : Finset ℕ) := by rw [hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · have hmem : (11 : ℕ) ∈ ({2, 3, 7, q} : Finset ℕ) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · have hmem : (7 : ℕ) ∈ ({2, 3, 11, 13} : Finset ℕ) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
