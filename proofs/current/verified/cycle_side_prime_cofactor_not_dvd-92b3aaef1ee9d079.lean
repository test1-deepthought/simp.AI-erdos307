theorem cycle_side_prime_cofactor_not_dvd (M N S : ℕ) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hS : S ∈ N.primeFactors) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (N / S) % S ≠ 0 := by
  intro h
  have hpS : Nat.Prime S := Nat.prime_of_mem_primeFactors hS
  have hdvd : S ∣ N := Nat.dvd_of_mem_primeFactors hS
  have hS2 : S * S ∣ N := by
    have h1 : S ∣ N / S := Nat.dvd_of_mod_eq_zero h
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    have hNsplit : S * (N / S) = N := Nat.mul_div_cancel' hdvd
    calc N = S * (N / S) := hNsplit.symm
      _ = S * (S * k) := by rw [hk]
      _ = S * S * k := by ring
  exact (Nat.squarefree_iff_prime_squarefree.mp hsqN) S hpS hS2
