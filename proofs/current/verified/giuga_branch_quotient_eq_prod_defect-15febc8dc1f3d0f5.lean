theorem giuga_branch_quotient_eq_prod_defect (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hdvd : ∀ p ∈ M.primeFactors, p ∣ (M / p + 4)) :
    (∏ p ∈ M.primeFactors, (M / p + 4)) / M = ∏ p ∈ M.primeFactors, ((M / p + 4) / p) := by
  have hM0 : M ≠ 0 := by omega
  have hprod : ∏ p ∈ M.primeFactors, p = M := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hM0]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd, pow_one]
  have hsplit :
      ∏ p ∈ M.primeFactors, (M / p + 4) =
        M * ∏ p ∈ M.primeFactors, ((M / p + 4) / p) := by
    have h1 : ∏ p ∈ M.primeFactors, (M / p + 4)
        = ∏ p ∈ M.primeFactors, (p * ((M / p + 4) / p)) := by
      refine Finset.prod_congr rfl ?_
      intro p hp
      exact (Nat.mul_div_cancel' (hdvd p hp)).symm
    rw [h1, Finset.prod_mul_distrib, hprod]
  rw [hsplit]
  exact Nat.mul_div_cancel_left (∏ p ∈ M.primeFactors, ((M / p + 4) / p)) (by omega)
