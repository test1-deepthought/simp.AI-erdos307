theorem not_cycle_odd_deriv_ne_two_mod_four :
    ¬ (∀ M N : ℕ, 2 ≤ M → 2 ≤ N → Odd M →
      (∑ p ∈ M.primeFactors, M / p) = N → N % 4 ≠ 2) := by
  intro h
  have h3 : Nat.Prime 3 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have hpf : (21 : ℕ).primeFactors = {3, 7} := by
    rw [show (21 : ℕ) = 3 * 7 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors h3, Nat.Prime.primeFactors h7]
    decide
  have h21 : (∑ p ∈ (21 : ℕ).primeFactors, 21 / p) = 10 := by
    rw [hpf]
    simp
  have hodd : Odd (21 : ℕ) := ⟨10, by norm_num⟩
  exact h 21 10 (by norm_num) (by norm_num) hodd h21 (by norm_num)
