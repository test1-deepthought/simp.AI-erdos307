import Mathlib

theorem giuga_quotient_window_arith (M : ℕ) (h : 2981 < M) : 2981 * M ^ 19 < M ^ 20 := by
  have hpos : 0 < M ^ 19 := pow_pos (by omega : 0 < M) 19
  have hlt : 2981 * M ^ 19 < M * M ^ 19 := Nat.mul_lt_mul_of_pos_right h hpos
  have heq : M * M ^ 19 = M ^ 20 := by
    rw [mul_comm, ← pow_succ]
  rw [heq] at hlt
  exact hlt
