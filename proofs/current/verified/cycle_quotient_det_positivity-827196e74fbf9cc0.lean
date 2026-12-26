import Mathlib

theorem cycle_quotient_det_positivity (M N r s u v : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (h1 : r * N = M + r ^ 2 * u) (h2 : s * M = N + s ^ 2 * v)
    (hdet : r * s = 1) : u = 0 ∧ v = 0 ∧ r = 1 ∧ s = 1 := by
  have hr1 : r = 1 := by
    have hle : r * 1 ≤ r * s := Nat.mul_le_mul_left r hs
    rw [hdet, mul_one] at hle
    omega
  have hs1 : s = 1 := by
    have hle : 1 * s ≤ r * s := Nat.mul_le_mul_right s hr
    rw [hdet, one_mul] at hle
    omega
  rw [hr1] at h1
  rw [hs1] at h2
  have h1' : N = M + u := by simpa using h1
  have h2' : M = N + v := by simpa using h2
  refine ⟨by omega, by omega, hr1, hs1⟩
