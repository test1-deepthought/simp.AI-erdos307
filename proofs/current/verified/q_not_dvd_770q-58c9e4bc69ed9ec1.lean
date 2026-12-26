theorem q_not_dvd_770q (q N : ℕ) (hq : Nat.Prime q) (hq13 : 13 ≤ q)
    (hN : N = 719 * q + 770) : ¬ q ∣ N := by
  intro h
  have ha : q ∣ 719 * q + 770 := by rw [← hN]; exact h
  have hb : q ∣ 719 * q := ⟨719, by ring⟩
  have hsub := Nat.dvd_sub ha hb
  have heq : 719 * q + 770 - 719 * q = 770 := by omega
  rw [heq] at hsub
  have h770 : (770 : ℕ) = 2 * 5 * 7 * 11 := by norm_num
  rw [h770] at hsub
  have hle : q ≤ 11 := by
    rcases hq.dvd_mul.mp hsub with h1 | h1
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · exact le_trans (Nat.le_of_dvd (by norm_num) h3) (by norm_num)
        · exact le_trans (Nat.le_of_dvd (by norm_num) h3) (by norm_num)
      · exact le_trans (Nat.le_of_dvd (by norm_num) h2) (by norm_num)
    · exact Nat.le_of_dvd (by norm_num) h1
  omega
