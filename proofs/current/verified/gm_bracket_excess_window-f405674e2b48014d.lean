theorem gm_bracket_excess_window (k M N : ℕ) (hk : 1 ≤ k) (hM : 2 ≤ M) (hMN : N < 2 * M) (h : k ^ k * M ^ (k - 1) ≤ N ^ k) : k ^ k < 2 ^ k * M := by
  have hlt : N ^ k < (2 * M) ^ k := Nat.pow_lt_pow_left hMN (by omega)
  rw [mul_pow] at hlt
  have hpow : M ^ k = M ^ (k - 1) * M := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have h1 : k ^ k * M ^ (k - 1) < (2 ^ k * M) * M ^ (k - 1) := by
    calc k ^ k * M ^ (k - 1) ≤ N ^ k := h
      _ < 2 ^ k * M ^ k := hlt
      _ = 2 ^ k * (M ^ (k - 1) * M) := by rw [hpow]
      _ = (2 ^ k * M) * M ^ (k - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h1
