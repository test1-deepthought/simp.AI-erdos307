theorem primeFactors_10117 : (719 * 13 + 770).primeFactors = {67, 151} := by
  have h : (719 * 13 + 770 : ℕ) = 67 * 151 := by norm_num
  rw [h]
  have h67 : Nat.Prime 67 := by norm_num
  have h151 : Nat.Prime 151 := by norm_num
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num), h67.primeFactors, h151.primeFactors]
  norm_num
