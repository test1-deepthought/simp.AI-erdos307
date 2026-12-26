theorem not_no_odd_squarefree_deriv_two_mul_sub_four_card_le_eighteen :
    ¬ (∀ (M : ℕ), Squarefree M → Odd M → M.primeFactors.card ≤ 18 →
      (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4 → False) := by
  intro h
  exact h 1 squarefree_one ⟨0, by norm_num⟩ (by simp) (by simp)
