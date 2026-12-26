import Mathlib

theorem cycle_least_congruence_successor_window (M N r : ℕ) (hM : 1 ≤ M) (hr : 2 ≤ r)
    (hdiv : r ∣ M) (hN : ∃ t, 1 ≤ t ∧ N = M / r + r * t) : M + r ^ 2 ≤ r * N := by
  obtain ⟨t, ht, rfl⟩ := hN
  have h1 : r * (M / r) = M := Nat.mul_div_cancel' hdiv
  have h2 : r * (M / r + r * t) = M + r ^ 2 * t := by
    rw [Nat.mul_add, h1]
    ring
  rw [h2]
  have h3 : r ^ 2 ≤ r ^ 2 * t := by
    have := Nat.mul_le_mul_left (r ^ 2) ht
    simpa using this
  omega