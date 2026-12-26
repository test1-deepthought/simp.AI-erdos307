theorem sum_div_mod_prime_of_mem_primeFactors (M p : ℕ) (hM : Squarefree M)
    (hp : p ∈ M.primeFactors) :
    (∑ q ∈ M.primeFactors, M / q) % p = (M / p) % p := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add M.primeFactors (fun q => M / q) hp
  have hdvd : p ∣ ∑ q ∈ M.primeFactors.erase p, M / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (M / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hp_prime.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  have hsum_eq : (∑ q ∈ M.primeFactors, M / q) = M / p + p * k := by
    rw [← hsplit, hk, add_comm]
  rw [hsum_eq]
  exact Nat.add_mul_mod_self_left (M / p) p k

theorem cofactor_congruence_235p (p N q : ℕ) (hN : N = 31 * p + 30)
    (hsqN : Squarefree N) (hq : q ∈ N.primeFactors)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = 30 * p) :
    (q : ℤ) ∣ (30 * (p : ℤ) - ((N / q : ℕ) : ℤ)) := by
  have hmod : (30 * p) % q = (N / q) % q := by
    have h := sum_div_mod_prime_of_mem_primeFactors N q hsqN hq
    rwa [hNM] at h
  have hA : q * (30 * p / q) + (30 * p) % q = 30 * p := Nat.div_add_mod (30 * p) q
  have hB : q * ((N / q) / q) + (N / q) % q = N / q := Nat.div_add_mod (N / q) q
  have h1 : ((30 * p : ℕ) : ℤ)
      = (q : ℤ) * (((30 * p) / q : ℕ) : ℤ) + (((30 * p) % q : ℕ) : ℤ) := by
    have h0 := hA
    exact_mod_cast h0.symm
  have h2 : ((N / q : ℕ) : ℤ)
      = (q : ℤ) * (((N / q) / q : ℕ) : ℤ) + (((N / q) % q : ℕ) : ℤ) := by
    have h0 := hB
    exact_mod_cast h0.symm
  have hc : ((30 * p : ℕ) : ℤ) = 30 * (p : ℤ) := by push_cast; ring
  have hr : (((30 * p) % q : ℕ) : ℤ) = (((N / q) % q : ℕ) : ℤ) := by rw [hmod]
  refine ⟨(((30 * p) / q : ℕ) : ℤ) - (((N / q) / q : ℕ) : ℤ), ?_⟩
  have hd : (q : ℤ) * ((((30 * p) / q : ℕ) : ℤ) - (((N / q) / q : ℕ) : ℤ))
      = (q : ℤ) * (((30 * p) / q : ℕ) : ℤ) - (q : ℤ) * (((N / q) / q : ℕ) : ℤ) := by ring
  rw [hd]
  linarith [h1, h2, hc, hr]

theorem cofactor_prod_congruence_235p (p N : ℕ) (hN : N = 31 * p + 30)
    (hsqN : Squarefree N) (hNM : (∑ r ∈ N.primeFactors, N / r) = 30 * p) :
    ((N.primeFactors.prod id : ℕ) : ℤ)
      ∣ ∏ q ∈ N.primeFactors, (30 * (p : ℤ) * q - (N : ℤ)) := by
  have hprod : N.primeFactors.prod id = N := Nat.prod_primeFactors_of_squarefree hsqN
  have hcast : ((∏ q ∈ N.primeFactors, q : ℕ) : ℤ) = (N : ℤ) := by
    exact_mod_cast hprod
  have hcastZ : (∏ q ∈ N.primeFactors, (q : ℤ)) = (N : ℤ) := by
    have h0 := hcast
    rw [Nat.cast_prod] at h0
    exact h0
  rw [hprod]
  have key : (∏ q ∈ N.primeFactors, (q : ℤ))
      ∣ ∏ q ∈ N.primeFactors, (30 * (p : ℤ) * q - (N : ℤ)) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨c, hc⟩ := cofactor_congruence_235p p N q hN hsqN hq hNM
    have hNq : (N : ℤ) = (q : ℤ) * ((N / q : ℕ) : ℤ) := by
      have h0 : q * (N / q) = N := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
      exact_mod_cast h0.symm
    refine ⟨(q : ℤ) * c, ?_⟩
    calc 30 * (p : ℤ) * (q : ℤ) - (N : ℤ)
        = (q : ℤ) * (30 * (p : ℤ) - ((N / q : ℕ) : ℤ)) := by rw [hNq]; ring
      _ = (q : ℤ) * ((q : ℤ) * c) := by rw [hc]
  rw [hcastZ] at key
  exact key
