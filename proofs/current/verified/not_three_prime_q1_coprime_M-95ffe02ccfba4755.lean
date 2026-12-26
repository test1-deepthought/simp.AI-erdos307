
import Mathlib

theorem not_three_prime_q1_coprime_M : ¬ (∀ M q1 q2 q3 : ℕ, Nat.Prime q1 → Nat.Prime q2 → Nat.Prime q3 → q1 ≠ q2 → q1 ≠ q3 → q2 ≠ q3 → M = q1 * q2 + q1 * q3 + q2 * q3 → (q1 * q2 * q3).primeFactors.card = 3 → Nat.Coprime M (q1 * q2 * q3) → q1 ∣ q2 * q3 ∨ q1 ∣ M) := by
  intro H
  have hpf : (2 * 3 * 5 : ℕ).primeFactors.card = 3 := by
    have h : (2 * 3 * 5 : ℕ).primeFactors = {2, 3, 5} := by
      have h1 : (2 * 3 * 5 : ℕ) = 2 * (3 * 5) := by ring
      rw [h1, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
        Nat.Prime.primeFactors (by norm_num : Nat.Prime 3),
        Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
      decide
    rw [h]
    decide
  have h := H 31 2 3 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpf (by norm_num)
  omega
