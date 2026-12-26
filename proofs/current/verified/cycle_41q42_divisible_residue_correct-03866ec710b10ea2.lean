theorem cycle_41q42_divisible_residue_correct (q N : ℕ) (hN : N = 41 * q + 42) (h5 : 5 ∣ N) (hcong : 5 ∣ 42 * q - N / 5) : 25 ∣ 169 * q - 42 := by
  rcases h5 with ⟨d, rfl⟩
  have hdiv : 5 * d / 5 = d := by omega
  rw [hdiv] at hcong
  rcases hcong with ⟨c, hc⟩
  exact ⟨c, by omega⟩
