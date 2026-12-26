
theorem no_cycle_of_side_2_3_11_13 (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hPf : M.primeFactors = {2, 3, 11, 13}) : False := by
  have hM858 : M = 858 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsqM, hPf]
    decide
  subst hM858
  have hN859 : N = 859 := by
    rw [← hMN, hPf]
    decide
  have hprime859 : Nat.Prime 859 := by norm_num
  have hD : (∑ q ∈ N.primeFactors, N / q) = 1 := by
    rw [hN859, hprime859.primeFactors]
    decide
  rw [hD] at hNM
  exact absurd hNM (by decide)
