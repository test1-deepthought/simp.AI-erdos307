theorem least_prime_pair_congruence (M N r s q : ℕ) (hr : r ∣ M) (hs : s ∣ N) (hM : M = N / s + s ^ 2 * q) : r ∣ N + s ^ 3 * q := by
  have hs' : s * (N / s) = N := Nat.mul_div_cancel' hs
  have h2 : r ∣ N / s + s ^ 2 * q := by rw [← hM]; exact hr
  have h3 : r ∣ s * (N / s + s ^ 2 * q) := dvd_mul_of_dvd_right h2 s
  have h4 : s * (N / s + s ^ 2 * q) = N + s ^ 3 * q := by rw [Nat.mul_add, hs']; ring
  rwa [h4] at h3
