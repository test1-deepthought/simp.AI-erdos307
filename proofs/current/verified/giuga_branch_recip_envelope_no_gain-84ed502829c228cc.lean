theorem giuga_branch_recip_envelope_no_gain (K : ℕ)
    (hS : (∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) < 2 - 4 / 981075) :
    (∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) < 2 - 4 / ((3 : ℚ) ^ 1412) := by
  have hpow : (3 : ℚ) ^ 13 ≤ (3 : ℚ) ^ 1412 := by
    apply pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h13 : (981075 : ℚ) < (3 : ℚ) ^ 13 := by norm_num
  have hbig : (981075 : ℚ) < (3 : ℚ) ^ 1412 := lt_of_lt_of_le h13 hpow
  have h4 : (4 : ℚ) * 981075 < 4 * (3 : ℚ) ^ 1412 :=
    mul_lt_mul_of_pos_left hbig (by norm_num)
  have h1 : (4 : ℚ) / ((3 : ℚ) ^ 1412) ≤ 4 / 981075 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact le_of_lt h4
  have hge : (2 : ℚ) - 4 / 981075 ≤ 2 - 4 / ((3 : ℚ) ^ 1412) := by linarith
  exact lt_of_lt_of_le hS hge
