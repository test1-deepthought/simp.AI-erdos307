
-- MARKER7

theorem quotient_window_slack_30 : ∏ p ∈ (30 : ℕ).primeFactors, (p * 31 - 30) = 30 ^ 2 * 280 ∧ 1 ≤ (280 : ℕ) ∧ 280 * 30 ≤ 31 ^ (30 : ℕ).primeFactors.card := by
  have hpf : (30 : ℕ).primeFactors = ({2, 3, 5} : Finset ℕ) := by
    have h : (30 : ℕ) = 2 * 3 * 5 := by norm_num
    rw [h]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
        Nat.Prime.primeFactors (by norm_num : Nat.Prime 3),
        Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
    decide
  rw [hpf]
  decide
