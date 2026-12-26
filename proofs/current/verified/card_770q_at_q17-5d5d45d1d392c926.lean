import Mathlib

-- 719 * 17 + 770 = 12993 = 3 * 61 * 71, so its prime factor set is {3, 61, 71} and card = 3 < 17.
theorem card_770q_at_q17 : (719 * 17 + 770).primeFactors.card < 17 := by
  have e : (719 * 17 + 770 : ℕ) = 3 * 61 * 71 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h61 : Nat.Prime 61 := by norm_num
  have h71 : Nat.Prime 71 := by norm_num
  rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    h3.primeFactors, h61.primeFactors, h71.primeFactors]
  simp
