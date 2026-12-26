theorem odd_branch_larger_gt_m (m q1 q2 : ℕ) (hMfac : q1 + q2 = 2 * m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2) (hle : q1 ≤ q2) : m < q2 := by
  by_contra h
  have hle' : q2 ≤ m := by omega
  omega

theorem odd_branch_smaller_lt_m (m q1 q2 : ℕ) (hMfac : q1 + q2 = 2 * m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2) (hle : q1 ≤ q2) : q1 < m := by
  have hgt : m < q2 := odd_branch_larger_gt_m m q1 q2 hMfac hq1 hq2 hne hle
  omega
