theorem giuga_branch_M_ge_three_mul_five_pow (M r : ℕ) (hk : 1412 ≤ M.primeFactors.card) (hr3 : 3 ≤ r) (hrdvd : r ∣ M) (hcof : 5 ^ (M.primeFactors.card - 1) ≤ M / r) : 3 * 5 ^ 1411 ≤ M := by
  have hk1 : 1411 ≤ M.primeFactors.card - 1 := by omega
  have hpow : 5 ^ 1411 ≤ 5 ^ (M.primeFactors.card - 1) := Nat.pow_le_pow_right (by norm_num) hk1
  have h2 : 5 ^ 1411 ≤ M / r := le_trans hpow hcof
  have hmul : r * (M / r) = M := Nat.mul_div_cancel' hrdvd
  calc 3 * 5 ^ 1411 ≤ 3 * (M / r) := Nat.mul_le_mul_left 3 h2
    _ ≤ r * (M / r) := Nat.mul_le_mul_right (M / r) hr3
    _ = M := hmul
