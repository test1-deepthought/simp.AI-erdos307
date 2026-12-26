import Mathlib

theorem cycle_235p_r_dvd_930p_add_900 (p N r : ℕ) (hr : r ∈ N.primeFactors) (hrpos : 0 < r)
    (hle : N / r ≤ 30 * p)
    (hcong : r ^ 2 ∣ 31 * N + 900 * r) (hcof : r ∣ 30 * p - N / r) : r ∣ 930 * p + 900 := by
  have hrN : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  obtain ⟨k, hk⟩ := hrN
  have hNr : N / r = k := by
    rw [hk, Nat.mul_div_cancel_left _ hrpos]
  rw [hNr] at hle hcof
  have h1 : 31 * N + 900 * r = r * (31 * k + 900) := by rw [hk]; ring
  rw [h1] at hcong
  have h2 : r ∣ 31 * k + 900 := by
    have h3 : r * r ∣ r * (31 * k + 900) := by
      simpa [sq] using hcong
    exact Nat.dvd_of_mul_dvd_mul_left hrpos h3
  obtain ⟨t, ht⟩ := hcof
  have heq : 31 * (30 * p - k) + (31 * k + 900) = 930 * p + 900 := by omega
  rw [← heq]
  refine dvd_add ⟨31 * t, ?_⟩ h2
  rw [ht]; ring
