theorem odd_branch_q1q2_mod8_relation (m q1 q2 : ℕ) (hMfac : q1 + q2 = 2 * m) (hodd1 : Odd q1) (hodd2 : Odd q2) : (q1 * q2) % 8 = 1 ∨ (q1 * q2) % 8 = 3 ∨ (q1 * q2) % 8 = 5 ∨ (q1 * q2) % 8 = 7 := by
  have ho : Odd (q1 * q2) := hodd1.mul hodd2
  rcases ho with ⟨k, hk⟩
  omega