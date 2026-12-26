import Mathlib

theorem not_two_dvd_coprime_partner (M N : ℕ) (hcop : Nat.Coprime M N) (hEvenM : 2 ∣ M) : ¬ 2 ∣ N := by
  intro h2
  have hdvd : 2 ∣ Nat.gcd M N := Nat.dvd_gcd hEvenM h2
  rw [hcop.gcd_eq_one] at hdvd
  omega
