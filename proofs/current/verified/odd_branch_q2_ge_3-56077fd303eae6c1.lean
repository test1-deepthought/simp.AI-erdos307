import Mathlib

theorem odd_branch_q2_ge_3 (m q1 q2 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) :
    3 ≤ q2 := by
  have h2 : 2 ≤ q2 := hq2.two_le
  obtain ⟨k, hk⟩ := hodd2
  omega
