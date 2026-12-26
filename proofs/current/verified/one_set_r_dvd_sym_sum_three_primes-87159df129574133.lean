import Mathlib

theorem one_set_r_dvd_sym_sum_three_primes (r q1 q2 q3 : ℕ) (hr : Nat.Prime r)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3)
    (hne12 : q1 ≠ q2) (hne13 : q1 ≠ q3) (hne23 : q2 ≠ q3)
    (hlt1 : q1 < r) (hlt2 : q2 < r) (hlt3 : q3 < r)
    (hdvd : r ∣ q1 * q2 + q1 * q3 + q2 * q3) :
    r * r * r ≥ q1 * q2 + q1 * q3 + q2 * q3 ∧ r ∣ q1 * q2 + q1 * q3 + q2 * q3 ∧
      q1 * q2 + q1 * q3 + q2 * q3 < 3 * r * r := by
  have h12 : q1 * q2 < r * r := by
    have h1 : q1 * q2 < r * q2 := mul_lt_mul_of_pos_right hlt1 hq2.pos
    have h2 : r * q2 < r * r := mul_lt_mul_of_pos_left hlt2 hr.pos
    omega
  have h13 : q1 * q3 < r * r := by
    have h1 : q1 * q3 < r * q3 := mul_lt_mul_of_pos_right hlt1 hq3.pos
    have h2 : r * q3 < r * r := mul_lt_mul_of_pos_left hlt3 hr.pos
    omega
  have h23 : q2 * q3 < r * r := by
    have h1 : q2 * q3 < r * q3 := mul_lt_mul_of_pos_right hlt2 hq3.pos
    have h2 : r * q3 < r * r := mul_lt_mul_of_pos_left hlt3 hr.pos
    omega
  have hsum_lt : q1 * q2 + q1 * q3 + q2 * q3 < 3 * r * r := by
    have h3 : (3 : ℕ) * r * r = 3 * (r * r) := by ring
    omega
  have hr3 : 3 ≤ r := by
    have := hq1.two_le
    omega
  have hle : q1 * q2 + q1 * q3 + q2 * q3 ≤ r * r * r := by
    nlinarith [hsum_lt, hr3]
  exact ⟨hle, hdvd, hsum_lt⟩
