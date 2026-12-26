import Mathlib

theorem not_odd_sum_ge_nine_mod_two :
    ¬ (∀ (M : ℕ) (hM : Odd M) (hcard : 3 ≤ M.primeFactors.card)
        (hmin : ∀ p ∈ M.primeFactors, 3 ≤ p),
        15 ≤ ∑ p ∈ M.primeFactors, p ∧ ∑ p ∈ M.primeFactors, p % 2 = 1) := by
  intro H
  have hpf : Nat.primeFactors 1155 = {3, 5, 7, 11} := by
    have h1 : (1155 : ℕ) = 3 * (5 * (7 * 11)) := by norm_num
    rw [h1, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num)]
    simp [(by norm_num : Nat.Prime 3).primeFactors,
      (by norm_num : Nat.Prime 5).primeFactors,
      (by norm_num : Nat.Prime 7).primeFactors,
      (by norm_num : Nat.Prime 11).primeFactors]
    decide
  have hodd : Odd 1155 := by decide
  have hcard : 3 ≤ (Nat.primeFactors 1155).card := by rw [hpf]; decide
  have hmin : ∀ p ∈ Nat.primeFactors 1155, 3 ≤ p := by rw [hpf]; decide
  have h := H 1155 hodd hcard hmin
  rw [hpf] at h
  norm_num at h
