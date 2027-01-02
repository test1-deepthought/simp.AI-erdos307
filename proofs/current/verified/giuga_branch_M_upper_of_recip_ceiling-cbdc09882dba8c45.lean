-- Upper bound bridge: any strict reciprocal ceiling S < 2 caps M by 4/(2-S).

-- simp.AI include begin: giuga_branch_recip_sum_bound sha256=078429da3265c8acec33a4af15055c114f1acf75a32ef89676000ec25fe18e95
theorem giuga_branch_recip_sum_bound (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = 2 - 4 / (M : ℚ) := by
  have hM0 : (M : ℚ) ≠ 0 := by
    have hpos : 0 < M := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)
  have hcast : ((∑ q ∈ M.primeFactors, M / q : ℕ) : ℚ)
      = ∑ q ∈ M.primeFactors, (M : ℚ) / (q : ℚ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hqpos : (0 : ℕ) < q := (Nat.prime_of_mem_primeFactors hq).pos
    exact Nat.cast_div (Nat.dvd_of_mem_primeFactors hq) (by positivity)
  have hdiv : (∑ q ∈ M.primeFactors, (M : ℚ) / (q : ℚ))
      = (M : ℚ) * ∑ q ∈ M.primeFactors, (q : ℚ)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by rw [div_eq_mul_inv])
  have hrhs : ((∑ q ∈ M.primeFactors, M / q : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
    rw [h, Nat.cast_sub (by omega : 4 ≤ 2 * M)]
    push_cast
    ring
  have hsum : (M : ℚ) * (∑ q ∈ M.primeFactors, (q : ℚ)⁻¹) = 2 * (M : ℚ) - 4 := by
    rw [← hdiv, ← hcast, hrhs]
  have h1 : (∑ q ∈ M.primeFactors, (q : ℚ)⁻¹) = (2 * (M : ℚ) - 4) / (M : ℚ) := by
    rw [eq_div_iff hM0, mul_comm]
    exact hsum
  rw [h1]
  field_simp
-- simp.AI include end: giuga_branch_recip_sum_bound
theorem giuga_branch_M_upper_of_recip_ceiling (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (S : ℚ) (hle : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) ≤ S) (hS2 : S < 2) :
    (M : ℚ) ≤ 4 / (2 - S) := by
  have hsum := giuga_branch_recip_sum_bound M hM hsq h
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hden : 0 < 2 - S := by linarith
  have h4 : (4 : ℚ) / (M : ℚ) = 2 - ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
    rw [hsum]; ring
  have h2 : 2 - S ≤ (4 : ℚ) / (M : ℚ) := by
    rw [h4]; linarith
  have hmul : (M : ℚ) * (2 - S) ≤ 4 := by
    have hstep := mul_le_mul_of_nonneg_left h2 (le_of_lt hMpos)
    have h4M : (M : ℚ) * ((4 : ℚ) / (M : ℚ)) = 4 := by field_simp
    linarith [hstep, h4M]
  rw [le_div_iff₀ hden]
  exact hmul
