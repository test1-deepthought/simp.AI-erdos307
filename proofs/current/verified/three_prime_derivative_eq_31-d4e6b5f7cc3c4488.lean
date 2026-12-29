import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- simp.AI include begin: two_step_deriv_30_bounds sha256=83711755e6994d7e2551ae52130d3a39f1b70a436dda8650d73d275dd2ff3fbd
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
-- simp.AI include end: two_step_deriv_30_bounds


set_option autoImplicit false in
theorem three_prime_derivative_eq_31 : (∑ p ∈ (30 : ℕ).primeFactors, 30 / p) = 31 := by
  have localFact0 := @two_step_deriv_30_bounds
  intros
  first | solve_by_elim (config := { maxDepth := 8 }) | omega | linarith | grind only
