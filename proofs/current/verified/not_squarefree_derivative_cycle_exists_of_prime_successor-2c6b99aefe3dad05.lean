theorem not_squarefree_derivative_cycle_exists_of_prime_successor : ¬ (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M ∧ N.Prime) := by
  intro h
  obtain ⟨M, N, hM, hN, hcop, hsqM, hsqN, hMN, hNM, hP⟩ := h
  have hpf : N.primeFactors = {N} := hP.primeFactors
  have htwo : 2 ≤ N := hN
  have hsum : ∑ q ∈ N.primeFactors, N / q = 1 := by
    rw [hpf, Finset.sum_singleton]
    exact Nat.div_self (by omega)
  omega
