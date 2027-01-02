theorem odd_branch_q1_eq_three_giuga_form (m q1 q2 : ℕ)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) :
    (∑ r ∈ m.primeFactors, m / r) * 2 + 9 = 5 * m := by
  have hq1Z : (q1 : ℤ) = 3 := by rw [hq1eq]; norm_num
  have hsplitZ : (q1 : ℤ) * (q2 : ℤ) = (m : ℤ) + 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℤ) := by
    exact_mod_cast hsplit
  have hsumZ : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hMfac
  have key : ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℤ) * 2 + 9 = 5 * (m : ℤ) := by
    rw [hq1Z] at hsplitZ hsumZ
    linarith
  exact_mod_cast key
