import Mathlib

theorem odd_branch_half_ge_two (m q1 q2 : ℕ) (hMfac : q1 + q2 = 2 * m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) : 2 ≤ m := by
  have hq13 : 3 ≤ q1 := by
    have h2 := hq1.two_le
    have hne2 : q1 ≠ 2 := by
      intro h
      rw [h] at hodd1
      obtain ⟨k, hk⟩ := hodd1
      omega
    omega
  have hq23 : 3 ≤ q2 := by
    have h2 := hq2.two_le
    have hne2 : q2 ≠ 2 := by
      intro h
      rw [h] at hodd2
      obtain ⟨k, hk⟩ := hodd2
      omega
    omega
  have hsum : 8 ≤ q1 + q2 := by
    by_cases h1 : q1 = 3
    · have h2 : q2 ≠ 3 := by
        intro h2
        exact hne (h1.trans h2.symm)
      omega
    · omega
  omega
