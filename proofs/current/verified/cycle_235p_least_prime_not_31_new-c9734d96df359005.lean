import Mathlib

theorem cycle_235p_least_prime_not_31_new (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30) (hr : r ∈ N.primeFactors)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) : r ≠ 31 := by
  intro h
  have hdvd : 31 ∣ N := by
    rw [h] at hr
    exact Nat.dvd_of_mem_primeFactors hr
  rw [hN] at hdvd
  have h30 : 31 ∣ 30 := (Nat.dvd_add_right (dvd_mul_right 31 p)).mp hdvd
  have hle : 31 ≤ 30 := Nat.le_of_dvd (by norm_num : 0 < 30) h30
  omega
