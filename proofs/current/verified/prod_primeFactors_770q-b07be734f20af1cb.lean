theorem prod_primeFactors_770q (q N : ℕ) (hq : Nat.Prime q) (hq13 : 13 ≤ q)
    (hN : N = 719 * q + 770) (hsqN : Squarefree N)
    (hNM : (∑ s ∈ N.primeFactors, N / s) = 770 * q) :
    ∏ r ∈ N.primeFactors, r = 719 * q + 770 := by
  rw [Nat.prod_primeFactors_of_squarefree hsqN, hN]
