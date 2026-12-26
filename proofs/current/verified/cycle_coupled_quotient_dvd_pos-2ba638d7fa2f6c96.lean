import Mathlib

theorem cycle_coupled_quotient_dvd_pos (M N r s u v N' : ℕ) (hs : 0 < s)
    (h1 : r * N = M + r ^ 2 * u) (h2 : s * M = N + s ^ 2 * v) (hN : N = s * N') :
    s ∣ r ^ 2 * u + N' := by
  have hmul : s * M = s * (N' + s * v) := by
    have h : s * (N' + s * v) = s * N' + s ^ 2 * v := by ring
    rw [h, ← hN, ← h2]
  have hM : M = N' + s * v := Nat.mul_left_cancel hs hmul
  have h3 : r * (s * N') = N' + s * v + r ^ 2 * u := by
    have h := h1
    rw [hN, hM] at h
    exact h
  have hsum : r ^ 2 * u + N' + s * v = s * (r * N') := by
    calc r ^ 2 * u + N' + s * v = (N' + s * v) + r ^ 2 * u := by ring
      _ = r * (s * N') := h3.symm
      _ = s * (r * N') := by ring
  have hle : s * v ≤ s * (r * N') := by
    rw [← hsum]
    omega
  have hvv : v ≤ r * N' := Nat.le_of_mul_le_mul_left hle hs
  refine ⟨r * N' - v, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega
