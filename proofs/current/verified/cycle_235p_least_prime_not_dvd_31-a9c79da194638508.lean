import Mathlib

theorem cycle_235p_least_prime_not_dvd_31 (p N : ℕ) (hN : N = 31 * p + 30) : ¬ (31 ∣ N) := by
  intro h
  rw [hN] at h
  obtain ⟨k, hk⟩ := h
  have hge : p ≤ k := by omega
  have h30 : (31 : ℕ) ∣ 30 := ⟨k - p, by omega⟩
  omega
