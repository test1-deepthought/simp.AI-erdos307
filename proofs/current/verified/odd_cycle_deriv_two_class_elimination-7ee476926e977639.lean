theorem odd_cycle_deriv_two_class_elimination (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hMsq : Squarefree M) (hNsq : Squarefree N) (hModd : Odd M) (hNodd : Odd N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (h2M : (∑ p ∈ M.primeFactors, M / p) % 4 = 2) : False := by
  have hN : N % 4 = 2 := by omega
  obtain ⟨k, hk⟩ := hNodd
  omega
