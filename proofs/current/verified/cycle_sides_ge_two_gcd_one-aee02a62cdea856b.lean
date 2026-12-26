
theorem cycle_sides_ge_two_gcd_one (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    Nat.gcd M (∑ p ∈ M.primeFactors, M / p) = 1 := by
  rw [hMN]
  exact hcop
