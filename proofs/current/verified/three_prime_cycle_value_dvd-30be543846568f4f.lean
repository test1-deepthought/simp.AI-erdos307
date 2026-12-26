theorem three_prime_cycle_value_dvd (M q1 q2 q3 : ℕ) (hq1 : Nat.Prime q1)
    (hM : M = q2 * q3 + q1 * (q3 + q2)) :
    q1 ∣ M ↔ q1 ∣ q2 * q3 := by
  rw [hM]
  constructor
  · intro h
    have hc : q1 ∣ q1 * (q3 + q2) := ⟨q3 + q2, rfl⟩
    have hsub := Nat.dvd_sub h hc
    rwa [Nat.add_sub_cancel_right] at hsub
  · intro h
    exact dvd_add h ⟨q3 + q2, rfl⟩
