theorem nat_sub_mul_self_identity (N a : ℕ) : (N - a) * a = N * a - a ^ 2 := by
  rw [Nat.sub_mul, sq]

theorem sum_mul_sub_mul_le_sum_mul (s : Finset ℕ) (N : ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, f x ≤ N) : (∑ x ∈ s, (N - f x) * f x) = ∑ x ∈ s, (N * f x - f x ^ 2) := by
  apply Finset.sum_congr rfl
  intro x hx
  exact nat_sub_mul_self_identity N (f x)
