import Mathlib
theorem sqrt_lt_of_sq_lt {a b : ℕ} (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hle
  have hb : b ≤ a := by omega
  have hsq : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hb 2
  omega
