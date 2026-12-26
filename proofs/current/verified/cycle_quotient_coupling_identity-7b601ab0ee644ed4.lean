theorem cycle_quotient_coupling_identity (M N r s u v : ℕ) (h1 : r * N = M + r ^ 2 * u) (h2 : s * M = N + s ^ 2 * v) : (r * s - 1) * N = s ^ 2 * v + s * r ^ 2 * u := by
  have hX : r * s * N = N + (s ^ 2 * v + s * r ^ 2 * u) := by
    calc r * s * N = s * (r * N) := by ring
      _ = s * (M + r ^ 2 * u) := by rw [h1]
      _ = s * M + s * (r ^ 2 * u) := by ring
      _ = (N + s ^ 2 * v) + s * (r ^ 2 * u) := by rw [h2]
      _ = N + (s ^ 2 * v + s * r ^ 2 * u) := by ring
  rw [Nat.sub_one_mul]
  omega
