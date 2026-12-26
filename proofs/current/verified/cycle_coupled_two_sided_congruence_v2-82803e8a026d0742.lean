theorem coupled_two_sided_congruence (M N r s p q : ℕ) (hr : r ∣ M) (hs : s ∣ N) (hM : M = N / s + s ^ 2 * q) (hN : N = M / r + r ^ 2 * p) : r ∣ s ^ 3 * q + M / r := by
  have hs' : s * (N / s) = N := Nat.mul_div_cancel' hs
  have h1 : r ∣ N + s ^ 3 * q := by
    have h2 : r ∣ N / s + s ^ 2 * q := by rw [← hM]; exact hr
    have h3 : r ∣ s * (N / s + s ^ 2 * q) := dvd_mul_of_dvd_right h2 s
    have h4 : s * (N / s + s ^ 2 * q) = N + s ^ 3 * q := by
      rw [Nat.mul_add, hs']; ring
    rwa [h4] at h3
  have h2 : r ∣ r ^ 2 * p := ⟨r * p, by ring⟩
  have h3 : r ∣ (s ^ 3 * q + M / r) + r ^ 2 * p := by
    have e : (s ^ 3 * q + M / r) + r ^ 2 * p = N + s ^ 3 * q := by rw [hN]; ring
    rw [e]; exact h1
  have h4 : r ∣ r ^ 2 * p + (s ^ 3 * q + M / r) := by
    rw [Nat.add_comm]; exact h3
  exact (Nat.dvd_add_right h2).mp h4

theorem cycle_coupled_two_sided_congruence_v2 (M N r s p q : ℕ) (hr : r ∈ M.primeFactors) (hs : s ∈ N.primeFactors) (hq : M = N / s + s ^ 2 * q) (hp : N = M / r + r ^ 2 * p) : r ∣ s ^ 3 * q + M / r := by
  exact coupled_two_sided_congruence M N r s p q (Nat.dvd_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hs) hq hp
