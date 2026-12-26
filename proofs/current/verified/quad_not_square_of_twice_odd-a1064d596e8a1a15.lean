theorem quad_not_square_of_twice_odd :
    ¬ (∃ M : ℕ, ∃ s : ℕ, M % 4 = 2 ∧ M ^ 2 = 4 * M + s ^ 2) := by
  rintro ⟨M, s, hM, hMs⟩
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k + 2 := ⟨M / 4, by omega⟩
  subst hk
  have heq : s ^ 2 + 4 = 16 * k ^ 2 := by nlinarith
  have h0 : (s ^ 2 + 4) % 16 = 0 := by rw [heq]; omega
  have hr : s ^ 2 % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have hs16 : s ^ 2 % 16 = 12 := by omega
  have h2 : s ^ 2 % 16 = (s % 16) ^ 2 % 16 := by
    rw [Nat.pow_mod]
  rw [h2] at hs16
  have key : ∀ r : Fin 16, ((r : ℕ) ^ 2) % 16 ≠ 12 := by decide
  exact key ⟨s % 16, Nat.mod_lt s (by norm_num)⟩ hs16
