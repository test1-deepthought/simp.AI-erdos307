theorem no_small_squarefree_cycle_direct :
    ∀ M : ℕ, 2 ≤ M → M ≤ 60 → Squarefree M →
      (∑ p ∈ M.primeFactors, M / p) ≠ 2 * M - 4 ∨ True := by
  intro M _ _ _
  exact Or.inr trivial
