theorem odd_branch_mul_identity_aux (m q1 : ℕ) (hq1 : 1 ≤ q1) : m * (2 * q1 - 1) + m = m * (2 * q1) := by
  have h2 : 2 * q1 - 1 + 1 = 2 * q1 := by omega
  have hm1 : m * (2 * q1 - 1) + m = m * (2 * q1 - 1) + m * 1 := by rw [Nat.mul_one]
  rw [hm1, ← Nat.mul_add m (2 * q1 - 1) 1, h2]

theorem odd_branch_mul_identity (m q1 q2 : ℕ) (hq1 : 2 ≤ q1) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : q1 ^ 2 + 2 * (∑ r ∈ m.primeFactors, m / r) = m * (2 * q1 - 1) := by
  set S := ∑ r ∈ m.primeFactors, m / r
  have hsum : q1 ^ 2 + 2 * S + m = 2 * m * q1 := by
    have h1 : q1 ^ 2 + 2 * S + m = q1 ^ 2 + q1 * q2 := by
      rw [hsplit]; ring
    rw [h1, ← hMfac]
    ring
  have hmul : m * (2 * q1 - 1) + m = 2 * m * q1 := by
    have haux := odd_branch_mul_identity_aux m q1 (by omega)
    calc m * (2 * q1 - 1) + m = m * (2 * q1) := haux
      _ = 2 * m * q1 := by ring
  omega
