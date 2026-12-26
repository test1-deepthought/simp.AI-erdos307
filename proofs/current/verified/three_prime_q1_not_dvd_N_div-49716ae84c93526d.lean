theorem three_prime_q1_not_dvd_N_div (N q1 q2 q3 : ℕ) (hq1 : Nat.Prime q1)
    (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3) (hne12 : q1 ≠ q2) (hne13 : q1 ≠ q3)
    (hNfac : N = q1 * q2 * q3) : ¬ q1 ∣ N / q1 := by
  have hdiv : N / q1 = q2 * q3 := by
    rw [hNfac]
    have h : q1 * (q2 * q3) = q1 * q2 * q3 := by ring
    rw [← h]
    exact Nat.mul_div_cancel_left (q2 * q3) hq1.pos
  rw [hdiv]
  intro hd
  rcases ((Nat.Prime.dvd_mul hq1).1) hd with h | h
  · rcases hq2.eq_one_or_self_of_dvd q1 h with h1 | h1
    · exact hq1.ne_one h1
    · exact hne12 h1
  · rcases hq3.eq_one_or_self_of_dvd q1 h with h1 | h1
    · exact hq1.ne_one h1
    · exact hne13 h1
