
import Mathlib

theorem three_prime_deriv_lt_prod (q1 q2 q3 : ℕ) (h1 : 3 ≤ q1) (h2 : 5 ≤ q2) (h3 : 7 ≤ q3) :
    q1 * q2 + q1 * q3 + q2 * q3 < q1 * q2 * q3 := by
  have h1' : (3 : ℚ) ≤ q1 := by exact_mod_cast h1
  have h2' : (5 : ℚ) ≤ q2 := by exact_mod_cast h2
  have h3' : (7 : ℚ) ≤ q3 := by exact_mod_cast h3
  have a1 : (1 : ℚ) / q1 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h1'
  have a2 : (1 : ℚ) / q2 ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h2'
  have a3 : (1 : ℚ) / q3 ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) h3'
  have hnum : (1 : ℚ) / 3 + 1 / 5 + 1 / 7 < 1 := by norm_num
  have key : (1 : ℚ) / q1 + 1 / q2 + 1 / q3 < 1 := by linarith
  have hq1 : (0 : ℚ) < q1 := by linarith
  have hq2 : (0 : ℚ) < q2 := by linarith
  have hq3 : (0 : ℚ) < q3 := by linarith
  have hpos : (0 : ℚ) < (q1 : ℚ) * q2 * q3 := by positivity
  have m := mul_lt_mul_of_pos_right key hpos
  have hL : (1 / (q1 : ℚ) + 1 / q2 + 1 / q3) * (q1 * q2 * q3)
      = (q2 : ℚ) * q3 + (q1 : ℚ) * q3 + (q1 : ℚ) * q2 := by
    field_simp
  have hR : (1 : ℚ) * ((q1 : ℚ) * q2 * q3) = (q1 : ℚ) * q2 * q3 := by ring
  rw [hL, hR] at m
  have m2 : ((q1 * q2 + q1 * q3 + q2 * q3 : ℕ) : ℚ) < ((q1 * q2 * q3 : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast m2
