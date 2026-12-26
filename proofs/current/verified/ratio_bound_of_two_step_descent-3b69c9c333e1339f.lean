theorem inv_sum_eq_div' (N : ℕ) (hN : 2 ≤ N) : ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ = ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N := by
  have hN0 : (N : ℚ) ≠ 0 := by positivity
  have hstep : ∀ q ∈ N.primeFactors, (q : ℚ)⁻¹ = ((N / q : ℕ) : ℚ) / N := by
    intro q hq
    have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hqne : (q : ℚ) ≠ 0 := by
      have h := hqP.ne_zero
      exact_mod_cast h
    have hmul : (q : ℚ) * ((N / q : ℕ) : ℚ) = (N : ℚ) := by
      have h := Nat.mul_div_cancel' hqdvd
      exact_mod_cast h
    have h1 : (q : ℚ)⁻¹ * (N : ℚ) = ((N / q : ℕ) : ℚ) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hqne, one_mul]
    rw [eq_div_iff hN0]
    exact h1
  calc ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹
      = ∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℚ) / N := Finset.sum_congr rfl hstep
    _ = (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℚ)) / N := by rw [Finset.sum_div]
    _ = ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N := by rw [Nat.cast_sum]

theorem ratio_bound_of_two_step_descent (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hexc : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) (hcop : Nat.Coprime M (∑ p ∈ M.primeFactors, M / p)) (hpos : 2 ≤ ∑ p ∈ M.primeFactors, M / p) (hstep : ∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, (∑ p ∈ M.primeFactors, M / p) / q < M) : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, (q : ℚ)⁻¹) < 1 := by
  set N : ℕ := ∑ p ∈ M.primeFactors, M / p with hNdef
  have h1 : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    rw [inv_sum_eq_div' M hM, ← hNdef]
  have h2 : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N :=
    inv_sum_eq_div' N hpos
  rw [h1, h2]
  have hNpos0 : 0 < N := by omega
  have hNne : (N : ℚ) ≠ 0 := by
    exact_mod_cast hNpos0.ne'
  have hMpos : (0 : ℚ) < M := by
    exact_mod_cast (show 0 < M by omega)
  have hMne : (M : ℚ) ≠ 0 := hMpos.ne'
  have eq : ((N : ℚ) / M) * (((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N) = ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / M := by
    field_simp
  rw [eq]
  exact (div_lt_one hMpos).2 (by exact_mod_cast hstep)
