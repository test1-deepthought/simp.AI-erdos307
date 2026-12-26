theorem deriv_recip_identity (N : ℕ) (hN : 2 ≤ N) :
    ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) = (N : ℚ) * ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro q hq
  have hqpos : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
  have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hqne : (q : ℚ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have h : (N : ℚ) = (q : ℚ) * ((N / q : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  rw [h, mul_comm (q : ℚ) ((N / q : ℕ) : ℚ)]
  exact (mul_inv_cancel_right₀ hqne ((N / q : ℕ) : ℚ)).symm
