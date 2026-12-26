import Mathlib

theorem odd_branch_squeeze_step (m q1 q2 r : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hMeq : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) (hr : r ∈ m.primeFactors) (hr2 : r ≠ 2) (hcard : 9 ≤ m.primeFactors.card) (hfloor : r ^ 8 ≤ m / r) : r ^ 8 ≤ q1 ^ 2 + 2 * (∑ s ∈ m.primeFactors, m / s) := by
  have htarget_ge : m ≤ q1 ^ 2 + 2 * (∑ s ∈ m.primeFactors, m / s) := by
    nlinarith [hsplit, hMeq, hq1.two_le]
  calc
    r ^ 8 ≤ m / r := hfloor
    _ ≤ m := Nat.div_le_self m r
    _ ≤ q1 ^ 2 + 2 * (∑ s ∈ m.primeFactors, m / s) := htarget_ge
