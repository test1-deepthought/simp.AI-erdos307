theorem lift_congruence_valuation_one (r T D : ℕ) (hr : Nat.Prime r)
    (hD : ¬ r ∣ D) (hcong : Nat.ModEq (r * r) T (r * D)) :
    r ∣ T ∧ ¬ ((r * r) ∣ T) := by
  constructor
  · have h1 : Nat.ModEq r T (r * D) := Nat.ModEq.of_dvd (⟨r, by ring⟩ : r ∣ r * r) hcong
    have h2 : T % r = 0 := by
      rw [h1]
      exact Nat.mod_eq_zero_of_dvd ⟨D, by ring⟩
    exact Nat.dvd_of_mod_eq_zero h2
  · intro h2
    have h3 : T % (r * r) = 0 := Nat.mod_eq_zero_of_dvd h2
    have h4 : (r * D) % (r * r) = 0 := by rw [← hcong]; exact h3
    have h5 : r * r ∣ r * D := Nat.dvd_of_mod_eq_zero h4
    obtain ⟨k, hk⟩ := h5
    have h6 : r * D = r * (r * k) := by rw [hk]; ring
    have h7 : D = r * k := Nat.mul_left_cancel hr.pos h6
    exact hD ⟨k, h7⟩
