import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem max_five_swap_sum_lt_30_31_refutation :
    ¬ ((∑ p ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,231,233,239,241,251,281,283,293,307,311} : Finset ℕ), (1 : ℚ) / (p : ℚ)) < (30 : ℚ) / 31) := by
  norm_num [Finset.sum_insert]
