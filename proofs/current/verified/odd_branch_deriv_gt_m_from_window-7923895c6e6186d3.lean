import Mathlib

-- simp.AI include begin: odd_branch_excess sha256=257da3a5e331b5a21d1c2a3ae95afeb374517793b17a183b72e430f411977807
/-! ## Reciprocal excess on the half of the odd two-element branch

If `q1, q2` are distinct odd primes with `q1 + q2 = 2m` and `q1*q2 = m + 2*D(m)`,
then the larger of `q1, q2` exceeds `m` and the other is at least `3`, so
`3*(m+1) <= q1*q2 = m + 2*D(m)`, hence `m < D(m)`, i.e. `S(m) > 1`. -/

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

theorem odd_branch_excess (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : (1 : ℚ) < ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ := by
  have hq13 : 3 ≤ q1 := by
    have h2 := hq1.two_le
    have hne2 : q1 ≠ 2 := by
      intro h
      rw [h] at hodd1
      obtain ⟨k, hk⟩ := hodd1
      omega
    omega
  have hq23 : 3 ≤ q2 := by
    have h2 := hq2.two_le
    have hne2 : q2 ≠ 2 := by
      intro h
      rw [h] at hodd2
      obtain ⟨k, hk⟩ := hodd2
      omega
    omega
  have hprod : 3 * (m + 1) ≤ q1 * q2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : m + 1 ≤ q2 := by omega
      exact Nat.mul_le_mul hq13 h1
    · have h1 : m + 1 ≤ q1 := by omega
      have := Nat.mul_le_mul hq23 h1
      rwa [mul_comm q2 q1] at this
  have hmD : m < ∑ r ∈ m.primeFactors, m / r := by omega
  rw [inv_sum_eq_div m hm hsqm, one_lt_div (by positivity : (0 : ℚ) < (m : ℚ))]
  exact_mod_cast hmD
-- simp.AI include end: odd_branch_excess
theorem odd_branch_deriv_gt_m_from_window (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : m < ∑ r ∈ m.primeFactors, m / r := by
  have hS := odd_branch_excess m q1 q2 hm hsq hq1 hq2 hodd1 hodd2 hne hMfac hsplit
  rw [inv_sum_eq_div m hm hsq] at hS
  have hpos : (0 : ℚ) < (m : ℚ) := by positivity
  have hmDq : (m : ℚ) < ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) := by
    have := (one_lt_div hpos).mp hS
    simpa using this
  exact_mod_cast hmDq
