theorem nat_sub_mul_self_identity (N a : ℕ) : (N - a) * a = N * a - a ^ 2 := by
  rw [Nat.sub_mul, sq]
