theorem two_step_deriv_210 :
    (∑ q ∈ (∑ p ∈ (210 : ℕ).primeFactors, 210 / p).primeFactors,
        (∑ p ∈ (210 : ℕ).primeFactors, 210 / p) / q) = 32 := by
  have hp2 : Nat.Prime 2 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have h1 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
    rw [show (210 : ℕ) = 2 * 105 by norm_num,
      Nat.primeFactors_mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (105 : ℕ) ≠ 0),
      show (105 : ℕ) = 3 * 35 by norm_num,
      Nat.primeFactors_mul (by norm_num : (3 : ℕ) ≠ 0) (by norm_num : (35 : ℕ) ≠ 0),
      show (35 : ℕ) = 5 * 7 by norm_num,
      Nat.primeFactors_mul (by norm_num : (5 : ℕ) ≠ 0) (by norm_num : (7 : ℕ) ≠ 0),
      hp2.primeFactors, hp3.primeFactors, hp5.primeFactors, hp7.primeFactors]
    decide
  have hsum : (∑ p ∈ (210 : ℕ).primeFactors, 210 / p) = 247 := by
    rw [h1]
    decide
  rw [hsum]
  have h2 : (247 : ℕ).primeFactors = {13, 19} := by
    rw [show (247 : ℕ) = 13 * 19 by norm_num,
      Nat.primeFactors_mul (by norm_num : (13 : ℕ) ≠ 0) (by norm_num : (19 : ℕ) ≠ 0),
      hp13.primeFactors, hp19.primeFactors]
    decide
  rw [h2]
  decide
