import Mathlib

theorem rat_mul_ne_one_of_common_prime (a b c d r : ℕ) (hr : Nat.Prime r)
    (hb : b ≠ 0) (hd : d ≠ 0)
    (hrb : r ∣ b) (hra : ¬ r ∣ a) (hrd : r ∣ d) (hrc : ¬ r ∣ c) :
    (a : ℚ) / b * ((c : ℚ) / d) ≠ 1 := by
  intro h
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hbq hdq), one_mul] at h
  have hnat : a * c = b * d := by exact_mod_cast h
  have hbd : r ∣ b * d := dvd_mul_of_dvd_left hrb d
  rw [← hnat] at hbd
  rcases (Nat.Prime.dvd_mul hr).mp hbd with h2 | h2
  · exact hra h2
  · exact hrc h2