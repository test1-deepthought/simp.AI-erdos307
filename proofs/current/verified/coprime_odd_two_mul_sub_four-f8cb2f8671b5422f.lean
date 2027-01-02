theorem coprime_odd_two_mul_sub_four (M : ℕ) (hodd : Odd M) : Nat.Coprime M (2 * M - 4) := by
  rcases Nat.lt_or_ge M 2 with hlt | hge
  · have hM1 : M = 1 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    subst hM1
    decide
  · have h2 : 2 * M - 4 = 2 * (M - 2) := by omega
    rw [h2]
    apply Nat.Coprime.mul_right
    · exact hodd.coprime_two_right
    · have hodd2 : Odd (M - 2) := by
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k - 1, by omega⟩
      have hc2 : Nat.Coprime M 2 := hodd.coprime_two_right
      exact (Nat.coprime_self_sub_right hge).mpr hc2
