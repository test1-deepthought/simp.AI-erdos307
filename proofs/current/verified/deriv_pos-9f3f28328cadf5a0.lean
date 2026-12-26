theorem deriv_pos (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) :
    0 < ∑ p ∈ M.primeFactors, M / p := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
  have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
  refine Finset.sum_pos (fun q hq => ?_) ⟨p, hmem⟩
  obtain ⟨hqprime, hqdvd, -⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hqprime.pos
