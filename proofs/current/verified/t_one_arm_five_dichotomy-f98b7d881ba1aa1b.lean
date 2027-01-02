theorem t_one_arm_five_dichotomy (m : ℕ) (hm : 2 ≤ m) (hP : Nat.Prime (m + 4))
    (hM2 : Nat.Prime (m * (m + 4) - 2)) : 5 ∣ m ∨ m % 5 = 3 := by
  by_cases h5 : 5 ∣ m
  · exact Or.inl h5
  · right
    have hm0 : m % 5 ≠ 0 := fun h0 => h5 (Nat.dvd_of_mod_eq_zero h0)
    have hlt : m % 5 < 5 := Nat.mod_lt m (by norm_num)
    have hne1 : m % 5 ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ : ∃ k, m = 5 * k + 1 := ⟨m / 5, by omega⟩
      have hdvd : 5 ∣ m + 4 := by
        refine ⟨k + 1, ?_⟩
        rw [hk]; ring
      rcases hP.eq_one_or_self_of_dvd 5 hdvd with h3 | h3
      · omega
      · omega
    have hne2 : m % 5 ≠ 2 := by
      intro h2
      obtain ⟨k, hk⟩ : ∃ k, m = 5 * k + 2 := ⟨m / 5, by omega⟩
      have hdvd : 5 ∣ m * (m + 4) - 2 := by
        refine ⟨5 * k * k + 8 * k + 2, ?_⟩
        have hexp : (5 * k + 2) * (5 * k + 2 + 4) =
            5 * (5 * k * k + 8 * k + 2) + 2 := by ring
        rw [hk, hexp]; omega
      rcases hM2.eq_one_or_self_of_dvd 5 hdvd with h3 | h3
      · omega
      · have h7 : m * (m + 4) = 7 := by omega
        nlinarith
    have hne4 : m % 5 ≠ 4 := by
      intro h4
      obtain ⟨k, hk⟩ : ∃ k, m = 5 * k + 4 := ⟨m / 5, by omega⟩
      have hdvd : 5 ∣ m * (m + 4) - 2 := by
        refine ⟨5 * k * k + 12 * k + 6, ?_⟩
        have hexp : (5 * k + 4) * (5 * k + 4 + 4) =
            5 * (5 * k * k + 12 * k + 6) + 2 := by ring
        rw [hk, hexp]; omega
      rcases hM2.eq_one_or_self_of_dvd 5 hdvd with h3 | h3
      · omega
      · have h7 : m * (m + 4) = 7 := by omega
        nlinarith
    omega
