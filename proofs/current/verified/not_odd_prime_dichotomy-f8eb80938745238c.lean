theorem not_odd_prime_dichotomy : ¬ (∀ N : ℕ, 3 ≤ N → Odd N → Squarefree N → (∑ q ∈ N.primeFactors, N / q) ≠ N → N.primeFactors.card ≠ 1) := by
  intro h
  have hp3 : Nat.Prime 3 := by norm_num
  have hpf : ((3 : ℕ).primeFactors) = {3} := by
    rw [← Nat.toFinset_factors]; simp
  have hsum : (∑ q ∈ ((3 : ℕ).primeFactors), (3 : ℕ) / q) = 1 := by
    rw [hpf]; simp
  have hcard : ((3 : ℕ).primeFactors).card = 1 := by rw [hpf]; simp
  have h3 : Odd 3 := ⟨1, by norm_num⟩
  exact h 3 (by norm_num) h3 hp3.squarefree (by rw [hsum]; norm_num) hcard
