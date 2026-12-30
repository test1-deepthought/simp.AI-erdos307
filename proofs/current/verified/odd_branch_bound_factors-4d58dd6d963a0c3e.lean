theorem odd_branch_bound_factors (m q1 q2 : ℕ) (hsum : q1 + q2 = 2 * m)
    (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) :
    (2 : ℤ) * (∑ s ∈ m.primeFactors, ((m / s : ℕ) : ℤ)) + 9 - 5 * (m : ℤ)
      = ((q1 : ℤ) - 3) * ((q2 : ℤ) - 3) := by
  have hprodZ : (q1 : ℤ) * (q2 : ℤ)
      = (m : ℤ) + 2 * (∑ s ∈ m.primeFactors, ((m / s : ℕ) : ℤ)) := by
    exact_mod_cast hprod
  have hsumZ : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by
    exact_mod_cast hsum
  nlinarith [hprodZ, hsumZ]
