theorem giuga_squeeze_third_conjunct_unsat (r : ℕ) (hr : 2 ≤ r) :
    ¬ ((r : ℕ) ^ 18 ≤ 4 * r + 1) := by
  intro h
  have h16 : (16 : ℕ) ≤ r ^ 16 := by
    have h1 : (2 : ℕ) ^ 16 ≤ r ^ 16 := Nat.pow_le_pow_left hr 16
    have h2 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    omega
  have hkey : r ^ 18 = r ^ 2 * r ^ 16 := by ring
  have hge : (16 : ℕ) * r ^ 2 ≤ r ^ 18 := by
    rw [hkey, mul_comm (16 : ℕ) (r ^ 2)]
    exact Nat.mul_le_mul_left (r ^ 2) h16
  have hle : (16 : ℕ) * r ^ 2 ≤ 4 * r + 1 := le_trans hge h
  nlinarith
