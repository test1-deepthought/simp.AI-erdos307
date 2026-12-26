theorem odb_q2_bound_le_two_m (m q1 q2 : ℕ) (hm : 2 ≤ m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2) (hlt : q1 < q2)
    (hMeq : q1 + q2 = 2 * m) : q2 ≤ 2 * m := by
  have hq1ge : 2 ≤ q1 := hq1.two_le
  omega
