theorem three_prime_cycle_value_not_dvd (M q1 q2 q3 : ℕ) (hq1 : Nat.Prime q1)
    (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3) (hne12 : q1 ≠ q2) (hne13 : q1 ≠ q3)
    (hM : M = q2 * q3 + q1 * (q3 + q2)) : ¬ q1 ∣ M := by
  intro hd
  rw [hM] at hd
  have hc : q1 ∣ q1 * (q3 + q2) := ⟨q3 + q2, rfl⟩
  have h23 : q1 ∣ q2 * q3 := by
    have hsub := Nat.dvd_sub hd hc
    rwa [Nat.add_sub_cancel_right] at hsub
  rcases ((Nat.Prime.dvd_mul hq1).1) h23 with h | h
  · rcases hq2.eq_one_or_self_of_dvd q1 h with h1 | h1
    · exact hq1.ne_one h1
    · exact hne12 h1
  · rcases hq3.eq_one_or_self_of_dvd q1 h with h1 | h1
    · exact hq1.ne_one h1
    · exact hne13 h1
