theorem cycle_side_congruence_first_order (M N r : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hr : r ∈ M.primeFactors) :
    r ∣ N - M / r := by
  have hsum : (∑ p ∈ M.primeFactors, M / p) = M / r + ∑ p ∈ M.primeFactors.erase r, M / p := by
    rw [Finset.add_sum_erase _ _ hr]
  have hdiv : ∀ p ∈ M.primeFactors.erase r, r ∣ M / p := by
    intro p hp
    have hne : p ≠ r := Finset.ne_of_mem_erase hp
    have hmem : p ∈ M.primeFactors := Finset.mem_of_mem_erase hp
    have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors hmem
    have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    have hcop : Nat.Coprime r p := (Nat.coprime_primes hpr hp').mpr (Ne.symm hne)
    have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hmem
    have hrdvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
    obtain ⟨t, ht⟩ := hdvd
    have hrt : r ∣ p * t := by rw [← ht]; exact hrdvd
    obtain ⟨s, hs⟩ := (Nat.Coprime.dvd_of_dvd_mul_left hcop hrt)
    have hEq : M / p = r * s := by
      rw [ht, hs, Nat.mul_comm p (r * s)]
      exact Nat.mul_div_cancel (r * s) hp'.pos
    rw [hEq]
    exact dvd_mul_right r s
  have hsumdvd : r ∣ ∑ p ∈ M.primeFactors.erase r, M / p := Finset.dvd_sum hdiv
  have hN : N = M / r + ∑ p ∈ M.primeFactors.erase r, M / p := by
    rw [← hMN, hsum]
  rw [hN]
  have hsub : M / r + ∑ p ∈ M.primeFactors.erase r, M / p - M / r
      = ∑ p ∈ M.primeFactors.erase r, M / p := by omega
  rw [hsub]
  exact hsumdvd
