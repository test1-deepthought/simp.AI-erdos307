theorem not_cycle_coupled_two_sided_congruence :
    ¬ (∀ (M N r s q : ℕ), r ∈ M.primeFactors → s ∈ N.primeFactors → M = N / s + s ^ 2 * q → r ∣ s ^ 3 * q + M / r) := by
  intro h
  have h6 : (2 : ℕ) ∈ (6 : ℕ).primeFactors := by
    norm_num [Nat.mem_primeFactors]
  have h18 : (3 : ℕ) ∈ (18 : ℕ).primeFactors := by
    norm_num [Nat.mem_primeFactors]
  have h0 : (6 : ℕ) = 18 / 3 + 3 ^ 2 * 0 := by norm_num
  have hd := h 6 18 2 3 0 h6 h18 h0
  norm_num at hd
