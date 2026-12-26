import Mathlib

theorem cycle_235p_least_prime_ne_p (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30) (hr : r ∈ N.primeFactors) : r ≠ p := by
  intro h
  have hpdvd : p ∣ N := by
    rw [← h]
    exact (Nat.mem_primeFactors.mp hr).2.1
  have h30 : p ∣ 30 := by
    have hsub : p ∣ N - p * 31 := Nat.dvd_sub hpdvd (dvd_mul_right p 31)
    have hEq : N - p * 31 = 30 := by omega
    rwa [hEq] at hsub
  have h2 : p ∣ 2 * 3 * 5 := by
    have h30' : (30 : ℕ) = 2 * 3 * 5 := by norm_num
    rwa [h30'] at h30
  have hle : p ≤ 5 := by
    rcases hp.dvd_mul.mp h2 with h' | h'
    · rcases hp.dvd_mul.mp h' with h'' | h''
      · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h''
        omega
      · exact le_trans (Nat.le_of_dvd (by norm_num) h'') (by norm_num)
    · exact le_trans (Nat.le_of_dvd (by norm_num) h') (by norm_num)
  omega
