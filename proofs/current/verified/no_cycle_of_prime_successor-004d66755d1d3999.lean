
theorem no_cycle_of_prime_successor (M N : ℕ) (hM : 2 ≤ M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hp : Nat.Prime N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : False := by
  rw [hp.primeFactors] at hNM
  have hNpos : 0 < N := by
    have := hp.two_le
    omega
  simp only [Finset.sum_singleton] at hNM
  rw [Nat.div_self hNpos] at hNM
  omega
