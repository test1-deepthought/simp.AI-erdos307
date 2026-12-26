theorem no_cycle_770q_card_five_q17 :
    Squarefree (719 * 17 + 770) →
    (∑ q ∈ (719 * 17 + 770 : ℕ).primeFactors, (719 * 17 + 770) / q) = 770 * 17 → False := by
  intro _ hsum
  have h : (719 * 17 + 770 : ℕ) = 3 * 61 * 71 := by norm_num
  rw [h] at hsum
  have h3 : Nat.Prime 3 := by norm_num
  have h61 : Nat.Prime 61 := by norm_num
  have h71 : Nat.Prime 71 := by norm_num
  have h361 : (3 * 61 : ℕ).primeFactors = {3, 61} := by
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num), h3.primeFactors, h61.primeFactors]
    ext x; simp
  have hpf : (3 * 61 * 71 : ℕ).primeFactors = {3, 61, 71} := by
    rw [Nat.primeFactors_mul (a := 3 * 61) (b := 71) (by norm_num) (by norm_num), h361, h71.primeFactors]
    ext x; simp
  rw [hpf] at hsum
  norm_num at hsum
