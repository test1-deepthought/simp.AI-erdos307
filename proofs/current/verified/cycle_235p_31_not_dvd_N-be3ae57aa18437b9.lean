import Mathlib

theorem cycle_235p_31_not_dvd_N (p N : ℕ) (hp : Nat.Prime p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) : 31 ∉ N.primeFactors := by
  intro h
  have hdvd : 31 ∣ N := Nat.dvd_of_mem_primeFactors h
  rw [hN] at hdvd
  have h31 : 31 ∣ 31 * p := dvd_mul_right 31 p
  have h30 : 31 ∣ 30 := (Nat.dvd_add_right h31).mp hdvd
  have hle : 31 ≤ 30 := Nat.le_of_dvd (by norm_num : 0 < 30) h30
  omega
