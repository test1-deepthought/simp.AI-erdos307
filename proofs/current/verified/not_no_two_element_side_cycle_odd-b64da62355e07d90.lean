
theorem not_no_two_element_side_cycle_odd : ¬ (∀ M N : ℕ, 2 ≤ M → 2 ≤ N → Squarefree M →
    Squarefree N → (∑ q ∈ N.primeFactors, N / q) = M → N.primeFactors.card = 2 →
    (∀ q ∈ N.primeFactors, q ≠ 2) → False) := by
  intro h
  refine h 10 21 (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
