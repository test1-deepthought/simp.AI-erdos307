
theorem no_cycle_with_excess_side_30 (M N : ℕ) (hM : M = 30) (hN : 2 ≤ N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : False := by
  subst hM
  have hpf30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
    have e : (30 : ℕ) = 2 * 3 * 5 := by norm_num
    rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      (by norm_num : Nat.Prime 2).primeFactors,
      (by norm_num : Nat.Prime 3).primeFactors,
      (by norm_num : Nat.Prime 5).primeFactors]
    norm_num
  rw [hpf30] at hMN
  norm_num at hMN
  have hN31 : N = 31 := hMN.symm
  rw [hN31, (by norm_num : Nat.Prime 31).primeFactors] at hNM
  norm_num at hNM
