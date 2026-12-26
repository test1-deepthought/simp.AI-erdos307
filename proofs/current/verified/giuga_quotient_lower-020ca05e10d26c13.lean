theorem giuga_quotient_lower (M r k : ℕ) (hr : 3 ≤ r)
    (hk : M / r + 4 = r * k) (hfloor : r ^ 19 ≤ M / r) : r ^ 18 ≤ k := by
  have hmono : r ^ 19 ≤ r * k := by omega
  have hpos : 0 < r := by omega
  have e : r * r ^ 18 = r ^ 19 := by ring
  have h : r * r ^ 18 ≤ r * k := by rw [e]; exact hmono
  exact Nat.le_of_mul_le_mul_left h hpos
