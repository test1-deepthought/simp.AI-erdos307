import Mathlib

-- simp.AI include begin: side_ne_of_cycle sha256=6f48df8e2900497aa1006e3074f6a5f073efbfbb6138c8809a7dade4af3f441c
theorem side_ne_of_cycle (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M ≠ N := by
  intro hEq
  subst hEq
  have h1 : M = 1 := hcop.eq_one_of_dvd (dvd_refl M)
  omega
-- simp.AI include end: side_ne_of_cycle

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

theorem cycle_normal_form
    (h : ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M) :
    ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ M < N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M ∧
      (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  obtain ⟨M, N, hM, hN, hcop, hsqM, hsqN, hMN, hNM⟩ := h
  have hne : M ≠ N := side_ne_of_cycle M N hM hN hcop hsqN hMN hNM
  have key : ∀ a b : ℕ, 2 ≤ a → a < b → Squarefree a →
      (∑ p ∈ a.primeFactors, a / p) = b → (1 : ℚ) < ∑ p ∈ a.primeFactors, (p : ℚ)⁻¹ := by
    intro a b ha hlt hsa hD
    rw [inv_sum_eq_div a ha hsa, hD]
    have hapos : (0 : ℚ) < (a : ℚ) := by
      have h2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      linarith
    have hq : (a : ℚ) < (b : ℚ) := by exact_mod_cast hlt
    rw [one_lt_div hapos]
    exact hq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨M, N, hM, hN, hlt, hcop, hsqM, hsqN, hMN, hNM, key M N hM hlt hsqM hMN⟩
  · exact ⟨N, M, hN, hM, hgt, hcop.symm, hsqN, hsqM, hNM, hMN, key N M hN hgt hsqN hNM⟩
