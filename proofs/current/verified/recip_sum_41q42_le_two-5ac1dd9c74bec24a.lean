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

theorem recip_sum_41q42_le_two (q N : ℕ) (hq : Nat.Prime q) (hN : N = 41 * q + 42)
    (hsq : Squarefree N) (hNM : (∑ s ∈ N.primeFactors, N / s) = 42 * q) (hq11 : 11 ≤ q)
    (hcard : 16 ≤ N.primeFactors.card) :
    ∑ s ∈ N.primeFactors, (s : ℚ)⁻¹ ≤ 2 := by
  have hN2 : 2 ≤ N := by omega
  have h1 := inv_sum_eq_div N hN2 hsq
  rw [hNM] at h1
  rw [h1]
  have hNpos : (0 : ℚ) < (N : ℚ) := by
    have h0 : 0 < N := by omega
    exact_mod_cast h0
  have hNc : (N : ℚ) = 41 * (q : ℚ) + 42 := by exact_mod_cast hN
  have hqc : (11 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq11
  have hlhs : (((42 * q : ℕ)) : ℚ) = 42 * (q : ℚ) := by push_cast; ring
  rw [hlhs, div_le_iff₀ hNpos]
  nlinarith
