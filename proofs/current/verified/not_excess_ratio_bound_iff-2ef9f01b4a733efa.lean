import Mathlib

open Nat

-- target theorem placed after the inlined inv_sum_eq_div declaration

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

theorem not_excess_ratio_bound_iff (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hS : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) :
    ¬ (5 : ℚ) * ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) < 4 * (M : ℚ) := by
  intro h
  have hinv := inv_sum_eq_div M hM hsq
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hgt : (M : ℚ) < ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) := by
    have h1 := mul_lt_mul_of_pos_right hS hMpos
    rw [hinv] at h1
    have hMne : (M : ℚ) ≠ 0 := ne_of_gt hMpos
    rw [div_mul_cancel₀ _ hMne] at h1
    simpa using h1
  nlinarith [h, hgt]
