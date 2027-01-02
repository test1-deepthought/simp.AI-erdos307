theorem pow_succ_le_three_mul_pow (k : ℕ) (hk : 1 ≤ k) : (k + 1) ^ k ≤ 3 * k ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hle : ((1 : ℝ) + 1 / k) ^ k ≤ Real.exp 1 :=
    Real.one_add_div_pow_le_exp (m := k) (x := 1) (by linarith)
  have h3 : ((1 : ℝ) + 1 / k) ^ k ≤ 3 := hle.trans (le_of_lt Real.exp_one_lt_three)
  have hdiv : ((1 : ℝ) + 1 / k) = ((k : ℝ) + 1) / k := by field_simp
  rw [hdiv] at h3
  rw [div_pow] at h3
  have hkpow : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have hreal : ((k : ℝ) + 1) ^ k ≤ 3 * (k : ℝ) ^ k := by
    rw [div_le_iff₀ hkpow] at h3
    linarith
  exact_mod_cast hreal