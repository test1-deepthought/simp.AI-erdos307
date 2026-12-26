import Mathlib
theorem two_element_side_divisibility_probe (q1 q2 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2) (hcop : Nat.Coprime (q1 + q2) (q1 * q2)) (h1 : q1 ∣ q2) : False := by
  exact hne ((Nat.prime_dvd_prime_iff_eq hq1 hq2).mp h1)
