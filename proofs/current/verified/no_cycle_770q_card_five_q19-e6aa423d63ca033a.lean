theorem no_cycle_770q_card_five_q19 :
    Squarefree (719 * 19 + 770) →
    (∑ q ∈ (719 * 19 + 770 : ℕ).primeFactors, (719 * 19 + 770) / q) = 770 * 19 → False := by
  intro _ hsum
  have hN : (719 * 19 + 770 : ℕ) = 14431 := by norm_num
  rw [hN] at hsum
  have hp : Nat.Prime 14431 := by norm_num
  have hpf : (14431 : ℕ).primeFactors = {14431} := by
    simpa using (Nat.primeFactors_prime_pow (k := 1) (p := 14431) (by norm_num) hp)
  rw [hpf] at hsum
  norm_num at hsum
