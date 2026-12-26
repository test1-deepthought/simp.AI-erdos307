theorem not_excess_set_card_five_contains_two_or_three :
    ¬ ∀ (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hcard : P.card = 5)
        (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹), (2 : ℕ) ∈ P ∧ (3 : ℕ) ∈ P := by
  intro H
  have hP : ∀ p ∈ ({2, 5, 7, 11, 13} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hcard : ({2, 5, 7, 11, 13} : Finset ℕ).card = 5 := by decide
  have hsum : (1 : ℚ) < ∑ p ∈ ({2, 5, 7, 11, 13} : Finset ℕ), (p : ℚ)⁻¹ := by
    rw [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({5, 7, 11, 13} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7, 11, 13} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (7 : ℕ) ∉ ({11, 13} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (11 : ℕ) ∉ ({13} : Finset ℕ))]
    rw [Finset.sum_singleton]
    norm_num
  have h3 : (3 : ℕ) ∈ ({2, 5, 7, 11, 13} : Finset ℕ) := (H _ hP hcard hsum).2
  norm_num at h3
