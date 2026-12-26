theorem p_not_dvd_235p (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hN : N = 31 * p + 30) :
    ¬ (p ∣ N) := by
  intro h
  rw [hN] at h
  have h31 : p ∣ 31 * p := ⟨31, by ring⟩
  have h30 : p ∣ 30 := by
    have hsub := Nat.dvd_sub h h31
    have hEq : 31 * p + 30 - 31 * p = 30 := by omega
    rwa [hEq] at hsub
  have hsplit : (30 : ℕ) = 2 * 15 := by norm_num
  rw [hsplit] at h30
  rcases hp.dvd_mul.mp h30 with h2 | h15
  · have := Nat.le_of_dvd (by norm_num) h2
    omega
  · have hsplit2 : (15 : ℕ) = 3 * 5 := by norm_num
    rw [hsplit2] at h15
    rcases hp.dvd_mul.mp h15 with h3 | h5
    · have := Nat.le_of_dvd (by norm_num) h3
      omega
    · have := Nat.le_of_dvd (by norm_num) h5
      omega
