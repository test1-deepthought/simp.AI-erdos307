-- simp.AI include begin: three_mul_pow_le_four_pow_mul_product sha256=459b0bb390db6cd107d1a9d62df4de001ed4de99385a7ee409fed0a45eabac16
-- simp.AI include begin: pow_succ_le_three_mul_pow sha256=7a70472531f591ae2cd33a1525e9c8fc0df3fe33e713de500f37bc19f3f014f0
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
-- simp.AI include end: pow_succ_le_three_mul_pow

theorem three_mul_pow_le_four_pow_mul_product (k : ℕ) (hk : 14 ≤ k) :
    (3 * k) ^ k ≤ 4 ^ k * (3 ^ 5 * ∏ i ∈ Finset.range (k - 5), (3 * i + 11)) := by
  induction k, hk using Nat.le_induction with
  | base =>
      norm_num [Finset.prod_range_succ]
  | succ n hn ih =>
      have hpow := pow_succ_le_three_mul_pow n (by omega)
      have hn5 : n - 5 + 1 = (n + 1) - 5 := by omega
      have hprod : ∏ i ∈ Finset.range ((n + 1) - 5), (3 * i + 11)
          = (∏ i ∈ Finset.range (n - 5), (3 * i + 11)) * (3 * (n - 5) + 11) := by
        rw [← hn5, Finset.prod_range_succ]
      have hterm : 3 * (n - 5) + 11 = 3 * n - 4 := by omega
      rw [hprod, hterm]
      set P := ∏ i ∈ Finset.range (n - 5), (3 * i + 11)
      have hn4 : 9 * (n + 1) ≤ 4 * (3 * n - 4) := by omega
      calc (3 * (n + 1)) ^ (n + 1)
          = (3 * (n + 1)) * (3 * (n + 1)) ^ n := by
              rw [pow_succ]; ring
        _ = (3 * (n + 1)) * (3 ^ n * (n + 1) ^ n) := by
              rw [mul_pow]
        _ ≤ (3 * (n + 1)) * (3 ^ n * (3 * n ^ n)) := by
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
        _ = (9 * (n + 1)) * (3 * n) ^ n := by
              rw [mul_pow]; ring
        _ ≤ (4 * (3 * n - 4)) * (3 * n) ^ n := by
              exact Nat.mul_le_mul_right _ hn4
        _ ≤ (4 * (3 * n - 4)) * (4 ^ n * (3 ^ 5 * P)) := by
              exact Nat.mul_le_mul_left _ ih
        _ = 4 ^ (n + 1) * (3 ^ 5 * (P * (3 * n - 4))) := by
              rw [pow_succ]; ring
-- simp.AI include end: three_mul_pow_le_four_pow_mul_product

theorem quarter_pow_le_product (k : ℕ) (hk : 14 ≤ k) :
    (3 * k / 4) ^ k ≤ 3 ^ 5 * ∏ i ∈ Finset.range (k - 5), (3 * i + 11) := by
  have h := three_mul_pow_le_four_pow_mul_product k hk
  have hL : 4 * (3 * k / 4) ≤ 3 * k := by
    have := Nat.div_mul_le_self (3 * k) 4
    omega
  have hpowL : (4 * (3 * k / 4)) ^ k ≤ (3 * k) ^ k := Nat.pow_le_pow_left hL _
  rw [mul_pow] at hpowL
  have hle : 4 ^ k * (3 * k / 4) ^ k ≤ 4 ^ k * (3 ^ 5 * ∏ i ∈ Finset.range (k - 5), (3 * i + 11)) :=
    le_trans hpowL h
  exact Nat.le_of_mul_le_mul_left hle (by positivity)
