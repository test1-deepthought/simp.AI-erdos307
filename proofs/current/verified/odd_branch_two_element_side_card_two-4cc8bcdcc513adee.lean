import Mathlib

/-! ## Cardinality of the two-element side

For distinct primes `q1 ≠ q2`, `(q1*q2).primeFactors = {q1, q2}` has cardinality 2. -/

theorem odd_branch_two_element_side_card_two (q1 q2 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2) : (q1 * q2).primeFactors.card = 2 := by
  have hpf : (q1 * q2).primeFactors = {q1, q2} := by
    rw [Nat.primeFactors_mul hq1.ne_zero hq2.ne_zero,
      Nat.Prime.primeFactors hq1, Nat.Prime.primeFactors hq2,
      Finset.singleton_union]
  rw [hpf, Finset.card_pair hne]
