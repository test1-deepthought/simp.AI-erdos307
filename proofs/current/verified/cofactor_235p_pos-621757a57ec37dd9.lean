theorem cofactor_235p_pos (p N r : ℕ) (hp7 : 7 ≤ p) (hN : N = 31 * p + 30) (hr7 : 7 ≤ r) : 0 < 30 * p - N / r := by
  have hlt : N < r * (30 * p) := by
    rw [hN]
    nlinarith
  have hdiv : N / r < 30 * p := Nat.div_lt_of_lt_mul hlt
  exact Nat.sub_pos_of_lt hdiv