import Mathlib

theorem odd_branch_least_prime_squeeze_arith (m q2 r : ℕ) (hr : 2 ≤ r) (hfl : r ^ 8 ≤ m / r)
    (hcong : r ≤ q2 ^ 2 + 2 * (m / r)) (hq2 : q2 ≤ 2 * m) :
    r ^ 8 ≤ 4 * m ^ 2 + 2 * (m / r) := by
  -- the floor already gives r^8 <= m/r, and m/r <= 4m^2 + 2(m/r) trivially
  have h1 : m / r ≤ 4 * m ^ 2 + 2 * (m / r) := by
    have : m / r ≤ 2 * (m / r) := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  exact le_trans hfl h1
