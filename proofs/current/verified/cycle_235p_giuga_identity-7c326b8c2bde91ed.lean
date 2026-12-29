theorem cycle_235p_giuga_identity (p N : ℕ) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) : 30 * N = 31 * (∑ q ∈ N.primeFactors, N / q) + 900 := by
  rw [hderiv, hN]
  ring
