theorem prod_cofactor_eq_pow (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) :
    (∏ p ∈ M.primeFactors, M / p) = M ^ (M.primeFactors.card - 1) := by
  classical
  have hM0 : M ≠ 0 := by omega
  have hprod : (∏ p ∈ M.primeFactors, p) = M := by
    calc (∏ p ∈ M.primeFactors, p) = ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
          exact Finset.prod_congr rfl (fun p hp => by
            rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp), pow_one])
      _ = M := (Nat.prod_primeFactors_pow_factorization hM0).symm
  have hcast : ((∏ p ∈ M.primeFactors, M / p : ℕ) : ℚ) =
      ((M ^ (M.primeFactors.card - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    have hterm : ∀ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) = (M : ℚ) / (p : ℚ) := by
      intro p hp
      exact Nat.cast_div (Nat.dvd_of_mem_primeFactors hp) (by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity)
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    rw [Finset.prod_const, ← Nat.cast_prod, hprod, Nat.cast_pow]
    have hk : 1 ≤ M.primeFactors.card := by
      by_contra hcon
      push_neg at hcon
      have hzero : M.primeFactors.card = 0 := by omega
      have hempty : M.primeFactors = ∅ := Finset.card_eq_zero.mp hzero
      rw [hempty] at hprod
      simp at hprod
      omega
    have heqpow : (M : ℚ) ^ M.primeFactors.card =
        (M : ℚ) ^ (M.primeFactors.card - 1) * (M : ℚ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hne : (M : ℚ) ≠ 0 := by exact_mod_cast hM0
    rw [heqpow, mul_div_cancel_right₀ _ hne]
  exact_mod_cast hcast
