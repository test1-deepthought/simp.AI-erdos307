theorem not_cycle_31p30_weighted_sum_closed_v2 :
    ¬ ∀ p : ℕ,
      (∑ q ∈ ({2, 3, 5, p} : Finset ℕ), (30 * p - (30 * p) / q) * ((30 * p) / q))
        = (30 * p) ^ 2 - (15 * p) ^ 2 - (10 * p) ^ 2 - (6 * p) ^ 2 - 30 ^ 2 := by
  intro h
  have h7 := h 7
  revert h7
  decide
