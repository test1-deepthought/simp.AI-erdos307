theorem omega_n_is_three_of_cycle (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcard : N.primeFactors.card = 3) : ∃ q1 q2 q3 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ Nat.Prime q3 ∧ q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 ∧ N = q1 * q2 * q3 ∧ (∑ q ∈ N.primeFactors, N / q) = M := by
  obtain ⟨q1, q2, q3, hne12, hne13, hne23, hset⟩ := Finset.card_eq_three.mp hcard
  have hq1mem : q1 ∈ N.primeFactors := by rw [hset]; simp
  have hq2mem : q2 ∈ N.primeFactors := by rw [hset]; simp
  have hq3mem : q3 ∈ N.primeFactors := by rw [hset]; simp
  have hq1 : Nat.Prime q1 := Nat.prime_of_mem_primeFactors hq1mem
  have hq2 : Nat.Prime q2 := Nat.prime_of_mem_primeFactors hq2mem
  have hq3 : Nat.Prime q3 := Nat.prime_of_mem_primeFactors hq3mem
  have hprod : N = q1 * q2 * q3 := by
    have h := Nat.prod_primeFactors_of_squarefree hsqN
    rw [hset] at h
    simp [Finset.prod_insert, Finset.prod_singleton, hne12, hne13, hne23] at h
    rw [← h]
    ring
  exact ⟨q1, q2, q3, hq1, hq2, hq3, hne12, hne13, hne23, hprod, hNM⟩
