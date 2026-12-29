-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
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
-- simp.AI include end: inv_sum_eq_div

theorem odd_branch_u_exact (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹) = (q1 : ℚ) - 1 / 2 - (q1 : ℚ) ^ 2 / (2 * (m : ℚ)) := by
  have hmq : (m : ℚ) ≠ 0 := by
    have h : 0 < m := by omega
    have h' : (0 : ℚ) < (m : ℚ) := by exact_mod_cast h
    exact ne_of_gt h'
  have hsplit' : (q1 : ℚ) * (q2 : ℚ)
      = (m : ℚ) + 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) := by
    exact_mod_cast hsplit
  have hMfac' : (q1 : ℚ) + (q2 : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hMfac
  have hq2 : (q2 : ℚ) = 2 * (m : ℚ) - (q1 : ℚ) := by linarith [hMfac']
  have hS : 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ)
      = (q1 : ℚ) * (2 * (m : ℚ)) - (q1 : ℚ) ^ 2 - (m : ℚ) := by
    have h := hsplit'
    rw [hq2] at h
    nlinarith [h]
  rw [inv_sum_eq_div m hm hsqm]
  have h2 : ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ)
      = ((q1 : ℚ) * (2 * (m : ℚ)) - (q1 : ℚ) ^ 2 - (m : ℚ)) / 2 := by
    rw [← hS]; ring
  rw [h2]
  field_simp
  ring
