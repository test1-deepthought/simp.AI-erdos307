theorem three_prime_div_q1 (N q1 q2 q3 : ℕ) (hq1 : Nat.Prime q1) (hNfac : N = q1 * q2 * q3) : N / q1 = q2 * q3 := by
  rw [hNfac]
  have h : q1 * (q2 * q3) = q1 * q2 * q3 := by ring
  rw [← h]
  exact Nat.mul_div_cancel_left (q2 * q3) hq1.pos
