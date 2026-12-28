-- Supporting cast lemma (verified separately) is included below.

-- simp.AI include begin: e307_deriv_term_cast sha256=a824c9135a0bc81174666a0e5b3a01788bb844f61d23ee079dd5ae29e1d3580f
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
-- simp.AI include end: e307_deriv_term_cast

/-- Three-prime stratum bound: for squarefree `M ≥ 2` with exactly three prime
factors, `D(M) = ∑ M/p ≤ (3/2) * M < 2 * M`. -/
theorem e307_excess_deriv_lt_two_mul (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hcard : M.primeFactors.card = 3)
    (hS : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) :
    (∑ p ∈ M.primeFactors, M / p) < 2 * M := by
  set S := M.primeFactors with hSdef
  have hcast : ((∑ p ∈ S, M / p : ℕ) : ℚ) = ∑ p ∈ S, (M : ℚ) * (p : ℚ)⁻¹ := by
    push_cast
    exact Finset.sum_congr rfl (fun p hp => e307_deriv_term_cast M p hp)
  have hterm : ∀ p ∈ S, (p : ℚ)⁻¹ ≤ 1 / 2 := by
    intro p hp
    have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hpos : (0 : ℚ) < p := by linarith
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2
  have hrecip : ∑ p ∈ S, (p : ℚ)⁻¹ ≤ 3 * (1 / 2) := by
    calc ∑ p ∈ S, (p : ℚ)⁻¹ ≤ ∑ _p ∈ S, (1 / 2 : ℚ) := Finset.sum_le_sum hterm
      _ = (S.card : ℚ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 3 * (1 / 2) := by rw [hcard]; norm_num
  have hmain : ((∑ p ∈ S, M / p : ℕ) : ℚ) ≤ (M : ℚ) * (3 * (1 / 2)) := by
    rw [hcast, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hrecip (by positivity)
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have h : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    linarith
  have hcast2 : ((2 * M : ℕ) : ℚ) = 2 * (M : ℚ) := by push_cast; ring
  have hstrict : ((∑ p ∈ S, M / p : ℕ) : ℚ) < ((2 * M : ℕ) : ℚ) := by
    rw [hcast2]
    nlinarith
  exact_mod_cast hstrict
