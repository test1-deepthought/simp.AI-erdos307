import Mathlib

theorem two_element_side_odd_branch_aux (q1 q2 k : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2)
    (hk : q1 ^ 2 * q2 ^ 2 ∣ (q1 * q2 + (q1 + q2) ^ 2) ^ 2) : False := by
  have hX : q1 ∣ (q1 * q2 + (q1 + q2) ^ 2) := by
    have hd : q1 ∣ (q1 * q2 + (q1 + q2) ^ 2) ^ 2 := by
      obtain ⟨t, ht⟩ := hk
      have hq1sq : q1 ∣ q1 ^ 2 := dvd_pow_self q1 (by norm_num)
      have hdvd : q1 ∣ q1 ^ 2 * q2 ^ 2 := dvd_mul_of_dvd_left hq1sq _
      rw [ht]
      exact dvd_mul_of_dvd_left hdvd t
    exact hq1.dvd_of_dvd_pow hd
  have hq1M2 : q1 ∣ (q1 + q2) ^ 2 := by
    have hlt : q1 ∣ q1 * q2 := dvd_mul_right q1 q2
    have hsub : q1 ∣ (q1 * q2 + (q1 + q2) ^ 2) - (q1 * q2) :=
      Nat.dvd_sub hX hlt
    simpa using hsub
  have hq1M : q1 ∣ q1 + q2 := hq1.dvd_of_dvd_pow hq1M2
  have hq1q2 : q1 ∣ q2 := by
    have hsub : q1 ∣ (q1 + q2) - q1 := Nat.dvd_sub hq1M (dvd_refl q1)
    simpa using hsub
  have heq : q1 = q2 := (Nat.prime_dvd_prime_iff_eq hq1 hq2).mp hq1q2
  exact hne heq
