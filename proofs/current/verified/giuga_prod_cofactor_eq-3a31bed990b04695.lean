import Mathlib

theorem giuga_prod_cofactor_eq (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) :
    ∏ p ∈ M.primeFactors, (M / p) = M ^ (M.primeFactors.card - 1) := by
  have hprod : ∏ p ∈ M.primeFactors, p = M := Nat.prod_primeFactors_of_squarefree hsq
  have hne : M.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  have hc : 1 ≤ M.primeFactors.card := Finset.card_pos.mpr hne
  have hstep : ∏ p ∈ M.primeFactors, ((M / p) * p) = M ^ M.primeFactors.card := by
    rw [Finset.prod_congr rfl (fun p hp => Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp))]
    simp
  have hmul : (∏ p ∈ M.primeFactors, (M / p)) * M = M ^ M.primeFactors.card := by
    have h2 : (∏ p ∈ M.primeFactors, (M / p)) * M
        = (∏ p ∈ M.primeFactors, (M / p)) * (∏ p ∈ M.primeFactors, p) := by rw [hprod]
    rw [h2]
    exact (Finset.prod_mul_distrib).symm.trans hstep
  have hpow : M ^ M.primeFactors.card = M ^ (M.primeFactors.card - 1) * M := by
    conv_lhs => rw [show M.primeFactors.card = (M.primeFactors.card - 1) + 1 by omega]
    rw [Nat.pow_succ]
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) (by rw [hmul, hpow])
