
theorem not_twisted_least_prime_descent_arith : ¬ (∀ (M N r : ℕ), 2 ≤ M → Squarefree M → r ∈ M.primeFactors → Nat.Prime r → (∑ p ∈ M.primeFactors, M / p) = N → M < N → r * (N / r) = N ∧ M % r = 0 ∧ (N - M / r) % r = 0) := by
  intro h
  have hsq : Squarefree 30 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    have hle : p * p ≤ 30 := Nat.le_of_dvd (by norm_num) hd
    have hp5 : p ≤ 5 := by nlinarith
    interval_cases p <;> (norm_num at hp; try norm_num at hd)
  have hpf : (∑ p ∈ (30 : ℕ).primeFactors, 30 / p) = 31 := by decide +kernel
  have hmem : (2 : ℕ) ∈ (30 : ℕ).primeFactors := by decide +kernel
  have h30 := h 30 31 2 (by norm_num) hsq hmem (by norm_num) hpf (by norm_num)
  have h1 : 2 * (31 / 2) = 31 := h30.1
  norm_num at h1
