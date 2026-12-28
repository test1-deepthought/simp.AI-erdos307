theorem coprime_cross_eq_self (a b c d : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d) (h : a * c = b * d) : a = d ∧ b = c := by
  have had : a ∣ d := by
    have h1 : a ∣ b * d := by rw [← h]; exact ⟨c, rfl⟩
    exact hab.dvd_of_dvd_mul_left h1
  obtain ⟨k, hk⟩ := had
  have hc_eq : c = b * k := by
    have h2 : a * c = a * (b * k) := by rw [h, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) h2
  have hkc : k ∣ c := ⟨b, by rw [hc_eq]; ring⟩
  have hkd : k ∣ d := ⟨a, by rw [hk]; ring⟩
  have hk1 : k = 1 := by
    have : k ∣ Nat.gcd c d := Nat.dvd_gcd hkc hkd
    rw [hcd.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  subst hk1
  simp only [Nat.mul_one] at hk hc_eq
  exact ⟨hk.symm, hc_eq.symm⟩
