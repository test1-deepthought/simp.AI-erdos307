import Mathlib

theorem one_set_valuation_match (a b c d r : ℕ) (hr : Nat.Prime r) (hra : ¬ r ∣ a)
    (hrd : ¬ r ∣ d) (heq : a * c = b * d) (k : ℕ) : r ^ k ∣ b ↔ r ^ k ∣ c := by
  have hgr : Nat.Coprime r a := by
    have hdvd : Nat.gcd r a ∣ r := Nat.gcd_dvd_left r a
    rcases (Nat.dvd_prime hr).1 hdvd with h | h
    · exact h
    · exact absurd (h ▸ Nat.gcd_dvd_right r a) hra
  have hgrd : Nat.Coprime r d := by
    have hdvd : Nat.gcd r d ∣ r := Nat.gcd_dvd_left r d
    rcases (Nat.dvd_prime hr).1 hdvd with h | h
    · exact h
    · exact absurd (h ▸ Nat.gcd_dvd_right r d) hrd
  have hca : Nat.Coprime (r ^ k) a := Nat.Coprime.pow_left k hgr
  have hcd : Nat.Coprime (r ^ k) d := Nat.Coprime.pow_left k hgrd
  constructor
  · intro h
    have h2 : r ^ k ∣ a * c := by rw [heq]; exact dvd_mul_of_dvd_left h d
    exact hca.dvd_of_dvd_mul_left h2
  · intro h
    have h2 : r ^ k ∣ a * c := dvd_mul_of_dvd_right h a
    have h3 : r ^ k ∣ b * d := by rw [← heq]; exact h2
    exact hcd.dvd_of_dvd_mul_right h3
