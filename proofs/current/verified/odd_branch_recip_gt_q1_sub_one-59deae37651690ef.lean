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

theorem odd_branch_recip_gt_q1_sub_one (m q1 q2 : ℕ) (hq1 : 1 ≤ q1)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1m : q1 * q1 < m) :
    m * (q1 - 1) < ∑ r ∈ m.primeFactors, m / r := by
  have hid := odd_branch_D_linear_identity m q1 q2 hMfac hsplit
  set D := ∑ r ∈ m.primeFactors, m / r with hDs
  have h1 : (2 : ℤ) * (D : ℤ) + (m : ℤ) + (q1 : ℤ) ^ 2 = 2 * (m : ℤ) * (q1 : ℤ) := by
    exact_mod_cast hid
  have hq1sq : q1 ^ 2 < m := by simpa [pow_two] using hq1m
  have h2 : (q1 : ℤ) ^ 2 < (m : ℤ) := by exact_mod_cast hq1sq
  have hsub : ((q1 - 1 : ℕ) : ℤ) = (q1 : ℤ) - 1 := by
    simpa using Nat.cast_sub (R := ℤ) hq1
  have key : (m : ℤ) * ((q1 : ℤ) - 1) < (D : ℤ) := by nlinarith [h1, h2]
  have key' : ((m * (q1 - 1) : ℕ) : ℤ) < (D : ℤ) := by
    have hcast : ((m * (q1 - 1) : ℕ) : ℤ) = (m : ℤ) * ((q1 : ℤ) - 1) := by
      push_cast [hsub]
      ring
    rw [hcast]
    exact key
  exact_mod_cast key'
