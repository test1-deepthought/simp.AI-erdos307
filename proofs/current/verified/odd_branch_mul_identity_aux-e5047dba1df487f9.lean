theorem odd_branch_mul_identity_aux (m q1 : ℕ) (hq1 : 1 ≤ q1) : m * (2 * q1 - 1) + m = m * (2 * q1) := by
  have h2 : 2 * q1 - 1 + 1 = 2 * q1 := by omega
  have hm1 : m * (2 * q1 - 1) + m = m * (2 * q1 - 1) + m * 1 := by rw [Nat.mul_one]
  rw [hm1, ← Nat.mul_add m (2 * q1 - 1) 1, h2]
