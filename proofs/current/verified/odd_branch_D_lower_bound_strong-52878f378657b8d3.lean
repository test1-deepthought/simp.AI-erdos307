import Mathlib

theorem odd_branch_D_lower_bound_strong (m q1 q2 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : 5 * m ≤ 2 * (∑ r ∈ m.primeFactors, m / r) + 9 := by
  set D := ∑ r ∈ m.primeFactors, m / r with hDdef
  have hq1ge3 : 3 ≤ q1 := by
    obtain ⟨k, hk⟩ := hodd1
    have h2 := hq1.two_le
    omega
  have hq2ge3 : 3 ≤ q2 := by
    obtain ⟨k, hk⟩ := hodd2
    have h2 := hq2.two_le
    omega
  have hident : q1 * q2 + 9 = (q1 - 3) * (q2 - 3) + 6 * m := by
    have a1 : q1 = (q1 - 3) + 3 := (Nat.sub_add_cancel hq1ge3).symm
    have a2 : q2 = (q2 - 3) + 3 := (Nat.sub_add_cancel hq2ge3).symm
    nlinarith [hMfac, a1, a2]
  have hprod : 6 * m ≤ q1 * q2 + 9 := by
    rw [hident]
    exact Nat.le_add_left _ _
  have hfin : 5 * m ≤ 2 * D + 9 := by
    have hs : q1 * q2 = m + 2 * D := hsplit
    omega
  exact hfin
