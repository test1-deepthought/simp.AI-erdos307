import Mathlib

theorem one_set_numerator_divides_other (a b c d r : ℕ) (hr : Nat.Prime r) (hb : b ≠ 0) (hd : d ≠ 0)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d) (hrb : r ∣ b) (hra : ¬ r ∣ a) (hrd : ¬ r ∣ d)
    (heq : a * c = b * d) : r ∣ c := by
  have h : r ∣ a * c := by
    rw [heq]
    exact dvd_mul_of_dvd_left hrb d
  rcases hr.dvd_or_dvd h with h1 | h1
  · exact absurd h1 hra
  · exact h1
