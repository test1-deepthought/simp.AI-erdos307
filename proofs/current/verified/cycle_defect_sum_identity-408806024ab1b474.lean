theorem cycle_defect_sum_identity (M N : ℕ)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∑ p ∈ M.primeFactors, M / p) + (∑ q ∈ N.primeFactors, N / q) = M + N := by
  rw [hMN, hNM]
  omega