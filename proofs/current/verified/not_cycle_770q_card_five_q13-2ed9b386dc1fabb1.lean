theorem not_cycle_770q_card_five_q13_aux :
    (∑ q ∈ (719 * 13 + 770).primeFactors, (719 * 13 + 770) / q) = 218 := by
  have h : (719 * 13 + 770 : ℕ) = 67 * 151 := by norm_num
  rw [h]
  have h67 : Nat.Prime 67 := by norm_num
  have h151 : Nat.Prime 151 := by norm_num
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num), h67.primeFactors, h151.primeFactors]
  norm_num

theorem not_cycle_770q_card_five_q13 :
    ¬ (∑ q ∈ (719 * 13 + 770).primeFactors, (719 * 13 + 770) / q) = 770 * 13 := by
  rw [not_cycle_770q_card_five_q13_aux]
  norm_num
