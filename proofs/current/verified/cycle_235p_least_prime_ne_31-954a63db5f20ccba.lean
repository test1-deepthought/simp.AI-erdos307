import Mathlib

theorem cycle_235p_least_prime_ne_31 (p N r : ℕ) (hp : Nat.Prime p) (hN : N = 31 * p + 30)
    (hr : r ∈ N.primeFactors) (hr31 : r = 31) : False := by
  have hdvd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  rw [hr31, hN] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hge : p ≤ k := by omega
  have h30 : (31 : ℕ) ∣ 30 := ⟨k - p, by omega⟩
  omega
