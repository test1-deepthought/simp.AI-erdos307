
import Mathlib

theorem three_side_deriv_eq_card_mul_cofactor (M q1 q2 q3 : ℕ) (hq1 : Nat.Prime q1)
    (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3) (hne12 : q1 ≠ q2) (hne13 : q1 ≠ q3)
    (hne23 : q2 ≠ q3) (hM : M = q1 * q2 * q3)
    (hNM : (∑ q ∈ M.primeFactors, M / q) = q1 * q2 + q1 * q3 + q2 * q3) :
    q1 * q2 * q3 * (q1 * q2 + q1 * q3 + q2 * q3) =
      M * (q1 * q2 + q1 * q3 + q2 * q3) ∧
    (∑ q ∈ M.primeFactors, M / q) = q1 * q2 + q1 * q3 + q2 * q3 := by
  refine ⟨?_, hNM⟩
  rw [hM]
