import Mathlib

-- 719 * 13 + 770 = 10117 = 67 * 151, so its prime factor set is {67, 151} and card = 2 < 17.
theorem card_770q_at_q13 : (719 * 13 + 770).primeFactors.card < 17 := by
  have e : (719 * 13 + 770 : ℕ) = 67 * 151 := by norm_num
  have h67 : Nat.Prime 67 := by norm_num
  have h151 : Nat.Prime 151 := by norm_num
  rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num), h67.primeFactors, h151.primeFactors]
  simp
