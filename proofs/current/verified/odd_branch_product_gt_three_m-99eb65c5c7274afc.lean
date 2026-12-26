import Mathlib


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

theorem odd_branch_product_gt_three_m (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hexcess : (1 : ℚ) < ∑ r ∈ m.primeFactors, (r : ℚ)⁻¹) :
    3 * m < q1 * q2 := by
  have hinv : ∑ r ∈ m.primeFactors, (r : ℚ)⁻¹
      = ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) / m := inv_sum_eq_div m hm hsqm
  have hq : (1 : ℚ) < ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) / m := by
    rw [← hinv]; exact hexcess
  have hmq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hlt : (m : ℚ) < ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) := by
    have h := (lt_div_iff₀ hmq).mp hq
    simpa using h
  have hDgt : m < ∑ r ∈ m.primeFactors, m / r := by exact_mod_cast hlt
  omega
