-- counterexample: the first 20 odd primes

theorem not_odd_branch_env12_lt_six_fifths : ¬ (∀ (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q) → (∀ q ∈ S, q ≠ 2) → 12 ≤ S.card → ∑ q ∈ S, (q : ℚ)⁻¹ ≤ ∑ i ∈ Finset.range 12, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ ∧ ∑ q ∈ S, (q : ℚ)⁻¹ < 6 / 5) := by
  intro h
  let S : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73}
  have hS : ∀ q ∈ S, Nat.Prime q := by
    intro q hq
    simp [S] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hodd : ∀ q ∈ S, q ≠ 2 := by
    intro q hq
    simp [S] at hq
    omega
  have hcard : 12 ≤ S.card := by simp [S]
  have hmain := h S hS hodd hcard
  have hlt : ∑ q ∈ S, (q : ℚ)⁻¹ < 6 / 5 := hmain.2
  norm_num [S] at hlt
