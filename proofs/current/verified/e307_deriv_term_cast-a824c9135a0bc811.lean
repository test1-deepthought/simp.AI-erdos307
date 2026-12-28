
/-- Each summand `M / p` of the squarefree derivative, cast to `ℚ`, equals
`M * (1/p)`. -/
theorem e307_deriv_term_cast (M p : ℕ) (hp : p ∈ M.primeFactors) :
    ((M / p : ℕ) : ℚ) = (M : ℚ) * (p : ℚ)⁻¹ := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hp0 : (p : ℚ) ≠ 0 := by
    have h := hp_prime.pos
    positivity
  have hmul : (p : ℚ) * ((M / p : ℕ) : ℚ) = (M : ℚ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hp_dvd]
  calc ((M / p : ℕ) : ℚ)
      = (p : ℚ)⁻¹ * ((p : ℚ) * ((M / p : ℕ) : ℚ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
    _ = (p : ℚ)⁻¹ * (M : ℚ) := by rw [hmul]
    _ = (M : ℚ) * (p : ℚ)⁻¹ := by rw [mul_comm]
