import Mathlib

theorem odd_branch_m_large (m q2 r : ℕ) (hr : 2 ≤ r) (hfl : r ^ 8 ≤ m / r) (hq2 : q2 ≤ 2 * m) :
    256 ≤ 4 * m ^ 2 + 2 * m := by
  have h1 : 2 ^ 8 ≤ r ^ 8 := Nat.pow_le_pow_left hr 8
  have h2 : m / r ≤ m := Nat.div_le_self m r
  have h3 : m ≤ 4 * m ^ 2 + 2 * m := by
    have : m ≤ 2 * m := Nat.le_mul_of_pos_left m (by norm_num)
    omega
  omega
