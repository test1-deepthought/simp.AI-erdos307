theorem cyclic_expansion_two_sides (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hprod : M * N < (∑ p ∈ M.primeFactors, M / p) * (∑ q ∈ N.primeFactors, N / q)) : False := by
  rw [hMN, hNM] at hprod
  rw [Nat.mul_comm N M] at hprod
  exact Nat.lt_irrefl _ hprod