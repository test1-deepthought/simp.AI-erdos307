theorem two_k_add_one_sq_lt_two_pow (k : ℕ) (hk : 12 ≤ k) : (2 * k + 1) ^ 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (2 * (k + 1) + 1) ^ 2 < 2 * (2 * k + 1) ^ 2 := by
      have hk12 : 12 ≤ k := hk
      nlinarith
    have hmul : 2 * (2 * k + 1) ^ 2 < 2 * 2 ^ k := by
      have hsq : (2 * k + 1) ^ 2 < 2 ^ k := ih
      nlinarith
    have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by
      rw [pow_succ]
      ring
    exact lt_of_lt_of_eq (lt_trans hstep hmul) hpow
