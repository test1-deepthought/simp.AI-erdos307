theorem cycle_of_deficiency_two_step (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hS : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) :
    (∑ q ∈ N.primeFactors, N / q) < M → False := by
  intro hlt
  rw [hNM] at hlt
  exact absurd hlt (lt_irrefl M)
