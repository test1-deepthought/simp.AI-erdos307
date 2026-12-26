import Mathlib

theorem coprime_sq_mul_sub_one (r s : ℕ) (h : 1 ≤ r * s) : Nat.Coprime (s ^ 2) (r * s - 1) := by
  have hg : Nat.Coprime s (r * s - 1) := by
    unfold Nat.Coprime
    have hdg := Nat.gcd_dvd_left s (r * s - 1)
    have hdr := Nat.gcd_dvd_right s (r * s - 1)
    have hd1 : Nat.gcd s (r * s - 1) ∣ r * s := by
      simpa [Nat.mul_comm] using dvd_mul_of_dvd_left hdg r
    have hsub : Nat.gcd s (r * s - 1) ∣ r * s - (r * s - 1) := Nat.dvd_sub hd1 hdr
    have hone : r * s - (r * s - 1) = 1 := by omega
    rw [hone] at hsub
    exact Nat.dvd_one.mp hsub
  exact hg.pow_left 2
