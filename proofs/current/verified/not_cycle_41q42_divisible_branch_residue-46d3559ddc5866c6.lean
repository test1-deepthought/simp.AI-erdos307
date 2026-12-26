theorem not_cycle_41q42_divisible_branch_residue : ¬ (∀ q N : ℕ, N = 41 * q + 42 → 5 ∣ N → 5 ∣ 42 * q - N / 5 → 25 ∣ 169 * q + 42) := by
  intro h
  have h18 := h 18 780 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h18
