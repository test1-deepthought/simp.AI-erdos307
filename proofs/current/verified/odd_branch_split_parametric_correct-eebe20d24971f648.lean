theorem odd_branch_split_parametric_correct (q1 q2 m : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hsum : q1 + q2 = 2 * m) (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) :
    ((q1 : ℤ) - (m : ℤ)) ^ 2 = (m : ℤ) ^ 2 - (m : ℤ) - 2 * ((∑ s ∈ m.primeFactors, m / s : ℕ) : ℤ) ∧
    ((q1 : ℤ) - (m : ℤ)) ^ 2 = ((q2 : ℤ) - (m : ℤ)) ^ 2 := by
  have hsumZ : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hsum
  have hprodZ : (q1 : ℤ) * (q2 : ℤ) = (m : ℤ) + 2 * ((∑ s ∈ m.primeFactors, m / s : ℕ) : ℤ) := by
    exact_mod_cast hprod
  constructor
  · nlinarith [hsumZ, hprodZ]
  · nlinarith [hsumZ, hprodZ]
