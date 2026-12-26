import Mathlib

/-! ## Arithmetic consequence of the 2-adic split in the odd two-element branch

From the verified split `q1*q2 = m + 2*D(m)` (with `m = M/2` odd and squarefree)
one obtains `2*D(m) = q1*q2 - m`. -/

theorem two_element_odd_branch_deriv_half (m q1 q2 : ℕ) (hm : 3 ≤ m) (hoddm : Odd m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hN : q1 * q2 = m + 2 * (∑ p ∈ m.primeFactors, m / p)) : 2 * (∑ p ∈ m.primeFactors, m / p) = q1 * q2 - m := by
  rw [hN]
  omega
