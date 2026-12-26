
theorem inv_sum_eq_div (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by
  have hM0 : (M : ℚ) ≠ 0 := by positivity
  have hstep : ∀ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((M / p : ℕ) : ℚ) / M := by
    intro p hp
    have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hpne : (p : ℚ) ≠ 0 := by
      have h := hpP.ne_zero
      exact_mod_cast h
    have hmul : (p : ℚ) * ((M / p : ℕ) : ℚ) = (M : ℚ) := by
      have h := Nat.mul_div_cancel' hpdvd
      exact_mod_cast h
    have h1 : (p : ℚ)⁻¹ * (M : ℚ) = ((M / p : ℕ) : ℚ) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
    rw [eq_div_iff hM0]
    exact h1
  calc ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      = ∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) / M := Finset.sum_congr rfl hstep
    _ = (∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ)) / M := by rw [Finset.sum_div]
    _ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by rw [Nat.cast_sum]

theorem two_element_odd_recip_excess (M N q1 q2 : ℕ) (hM2 : 2 ≤ M) (hN2 : 2 ≤ N)
    (hsqM : Squarefree M) (hM : M = q1 + q2) (hN : N = q1 * q2)
    (hNM : (∑ q ∈ M.primeFactors, M / q) = N)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2) :
    (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  have hq1ge : 3 ≤ q1 := by
    obtain ⟨k, hk⟩ := hodd1
    have := hq1.two_le
    omega
  have hq2ge : 3 ≤ q2 := by
    obtain ⟨k, hk⟩ := hodd2
    have := hq2.two_le
    omega
  have hNgt : q1 + q2 < q1 * q2 := by nlinarith
  have hcast : ((q1 + q2 : ℕ) : ℚ) < ((q1 * q2 : ℕ) : ℚ) := by exact_mod_cast hNgt
  rw [inv_sum_eq_div M hM2 hsqM, hNM, hM, hN]
  have hpos : (0 : ℚ) < ((q1 + q2 : ℕ) : ℚ) := by positivity
  rw [one_lt_div hpos]
  exact hcast
