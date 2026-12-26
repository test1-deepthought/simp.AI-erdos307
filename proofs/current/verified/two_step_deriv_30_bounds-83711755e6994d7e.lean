theorem two_step_deriv_30_bounds :
    (∑ p ∈ (30 : ℕ).primeFactors, 30 / p) = 31 ∧
    (∑ q ∈ (∑ p ∈ (30 : ℕ).primeFactors, 30 / p).primeFactors,
        (∑ p ∈ (30 : ℕ).primeFactors, 30 / p) / q) < 30 := by
  have hp2 : Nat.Prime 2 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp31 : Nat.Prime 31 := by norm_num
  have h1 : (30 : ℕ).primeFactors = {2, 3, 5} := by
    rw [show (30 : ℕ) = 2 * 15 by norm_num,
      Nat.primeFactors_mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (15 : ℕ) ≠ 0),
      show (15 : ℕ) = 3 * 5 by norm_num,
      Nat.primeFactors_mul (by norm_num : (3 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0),
      hp2.primeFactors, hp3.primeFactors, hp5.primeFactors]
    decide
  have hsum : (∑ p ∈ (30 : ℕ).primeFactors, 30 / p) = 31 := by
    rw [h1]
    decide
  refine ⟨hsum, ?_⟩
  rw [hsum, hp31.primeFactors]
  decide
