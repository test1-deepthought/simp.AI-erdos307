theorem odd_branch_cofactor_sum_identity (m q1 q2 : ℕ)
    (hsplit : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) :
    q1 * q2 + m = 2 * (m + ∑ s ∈ m.primeFactors, m / s) := by
  omega
