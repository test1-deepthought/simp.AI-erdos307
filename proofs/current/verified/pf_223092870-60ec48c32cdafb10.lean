theorem pf_223092870 : (223092870 : ℕ).primeFactors = {2, 3, 5, 7, 11, 13, 17, 19, 23} := by
  norm_num [Nat.primeFactors]
