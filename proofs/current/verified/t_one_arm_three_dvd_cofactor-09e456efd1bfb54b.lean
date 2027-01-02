theorem t_one_arm_three_dvd_cofactor (m P : ℕ) (hm : 2 ≤ m) (hP : Nat.Prime P)
    (hPm : P = m + 4) (hM2 : Nat.Prime (m * (m + 4) - 2)) : 3 ∣ m := by
  by_contra h
  have hm0 : m % 3 ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
  have hcases : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
    have hdiv : 3 ∣ m * (m + 4) - 2 := by
      refine ⟨3 * k * k + 6 * k + 1, ?_⟩
      have hexp : (3 * k + 1) * (3 * k + 1 + 4) = 3 * (3 * k * k + 6 * k + 1) + 2 := by ring
      rw [hk, hexp]
      omega
    rcases hM2.eq_one_or_self_of_dvd 3 hdiv with h3 | h3
    · omega
    · have h5 : m * (m + 4) = 5 := by omega
      nlinarith
  · obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
    have hdiv : 3 ∣ P := by
      refine ⟨k + 2, ?_⟩
      rw [hPm, hk]
      ring
    rcases hP.eq_one_or_self_of_dvd 3 hdiv with h3 | h3
    · omega
    · omega
