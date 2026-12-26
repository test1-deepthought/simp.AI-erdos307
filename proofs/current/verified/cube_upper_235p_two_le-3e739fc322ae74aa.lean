import Mathlib

theorem cube_upper_235p_two_le (p N r : ℕ) (hp : Nat.Prime p) (hN : N = 31 * p + 30)
    (hr2 : 2 ≤ r) : N / r / r / r < 30 * p + r ^ 3 := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : N / r ≤ N / 2 := Nat.div_le_div_left hr2 (by norm_num)
  have h2 : N / 2 ≤ 30 * p := by rw [hN]; omega
  have h3 : N / r / r / r ≤ N / r := by
    have ha : N / r / r ≤ N / r := Nat.div_le_self _ _
    have hb : N / r / r / r ≤ N / r / r := Nat.div_le_self _ _
    omega
  have h4 : N / r / r / r ≤ 30 * p := le_trans h3 (le_trans h1 h2)
  exact lt_of_le_of_lt h4 (lt_add_of_pos_right (30 * p) (by positivity))
