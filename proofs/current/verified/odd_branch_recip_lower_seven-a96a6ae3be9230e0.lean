theorem odd_branch_two_D_lower (m q1 q2 D : ℕ) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * D) (hq1 : 5 ≤ q1) (hle : q1 ≤ q2) :
    7 * m ≤ 2 * D + 15 := by
  have hq2 : 5 ≤ q2 := le_trans hq1 hle
  have hq2m : m ≤ q2 := by omega
  have hA : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by omega
  have hB : (q1 : ℤ) * (q2 : ℤ) = (m : ℤ) + 2 * (D : ℤ) := by exact_mod_cast hsplit
  have hid : ((q1 : ℤ) - 3) * ((q2 : ℤ) - 3) = 2 * (D : ℤ) - 5 * (m : ℤ) + 9 := by
    nlinarith [hA, hB]
  have h1 : (5 : ℤ) ≤ (q1 : ℤ) := by exact_mod_cast hq1
  have h2 : (5 : ℤ) ≤ (q2 : ℤ) := by exact_mod_cast hq2
  have h3 : (m : ℤ) ≤ (q2 : ℤ) := by exact_mod_cast hq2m
  have hg : (0 : ℤ) ≤ (q2 : ℤ) - 3 := by linarith
  have hgut : 2 * ((q2 : ℤ) - 3) ≤ ((q1 : ℤ) - 3) * ((q2 : ℤ) - 3) := by nlinarith [hg, h1]
  have hlow : 2 * ((m : ℤ) - 3) ≤ 2 * ((q2 : ℤ) - 3) := by linarith
  linarith [hid, hgut, hlow]

theorem odd_branch_recip_lower_seven (m q1 q2 : ℕ) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ p ∈ m.primeFactors, m / p))
    (h5 : 5 ≤ q1) (hle : q1 ≤ q2) :
    7 * m ≤ 2 * (∑ p ∈ m.primeFactors, m / p) + 15 :=
  odd_branch_two_D_lower m q1 q2 (∑ p ∈ m.primeFactors, m / p) hMfac hsplit h5 hle