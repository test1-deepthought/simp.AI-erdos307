import Mathlib

theorem coupled_determinant_bound (M N r s u v : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (h1 : r * N = M + r ^ 2 * u) (h2 : s * M = N + s ^ 2 * v) :
    (r * s - 1) * N = s ^ 2 * v + s * r ^ 2 * u ∧ r * s - 1 ≤ s ^ 2 * v + s * r ^ 2 * u := by
  have hrs : 1 ≤ r * s := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hA : (r * s - 1) * N + N = r * s * N := by
    have h : r * s - 1 + 1 = r * s := Nat.sub_add_cancel hrs
    calc (r * s - 1) * N + N = (r * s - 1 + 1) * N := by ring
      _ = r * s * N := by rw [h]
  have hB : r * s * N = N + (s ^ 2 * v + s * r ^ 2 * u) := by
    have e : r * s * N = s * (r * N) := by ring
    rw [e, h1]
    have f : s * (M + r ^ 2 * u) = s * M + s * r ^ 2 * u := by ring
    rw [f, h2]
    ring
  have key : (r * s - 1) * N = s ^ 2 * v + s * r ^ 2 * u := by omega
  refine ⟨key, ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hle : (r * s - 1) * 1 ≤ (r * s - 1) * N := Nat.mul_le_mul_left _ hN1
  have hle' : r * s - 1 ≤ (r * s - 1) * N := by simpa using hle
  omega
