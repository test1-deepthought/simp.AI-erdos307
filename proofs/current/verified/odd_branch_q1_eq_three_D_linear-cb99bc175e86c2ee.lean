-- simp.AI include begin: odd_branch_D_linear_identity sha256=ad26d248688a8ef3c624ed5fc4d3f31e3e2ac6b43d29680b51763f286fe99f07
theorem odd_branch_D_linear_identity (m q1 q2 : ℕ)
    (hsum : q1 + q2 = 2 * m)
    (hprod : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    2 * (∑ r ∈ m.primeFactors, m / r) + m + q1 ^ 2 = 2 * m * q1 := by
  set D := ∑ r ∈ m.primeFactors, m / r with hD
  have hsum' : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hsum
  have hprod' : (q1 : ℤ) * (q2 : ℤ) = (m : ℤ) + 2 * (D : ℤ) := by exact_mod_cast hprod
  have hq2Z : (q2 : ℤ) = 2 * (m : ℤ) - (q1 : ℤ) := by omega
  have key : (q1 : ℤ) * (2 * (m : ℤ) - (q1 : ℤ)) = (m : ℤ) + 2 * (D : ℤ) := by
    rw [← hq2Z]; exact hprod'
  have hcast : ((2 * D + m + q1 ^ 2 : ℕ) : ℤ) = ((2 * m * q1 : ℕ) : ℤ) := by
    push_cast
    nlinarith [key]
  exact_mod_cast hcast
-- simp.AI include end: odd_branch_D_linear_identity

theorem odd_branch_q1_eq_three_D_linear (m q1 q2 : ℕ) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) : 2 * (∑ r ∈ m.primeFactors, m / r) = 5 * m - 9 := by
  have h := odd_branch_D_linear_identity m q1 q2 hMfac hsplit
  rw [hq1eq] at h
  have h9 : (3 : ℕ) ^ 2 = 9 := by norm_num
  rw [h9] at h
  omega
