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

theorem cycle_235p_sq_congruence (p N q : ℕ) (hN : N = 31 * p + 30)
    (hsqN : Squarefree N) (hq : q ∈ N.primeFactors)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = 30 * p) :
    ((q : ℤ) ^ 2) ∣ (30 * (p : ℤ) * (q : ℤ) - (31 * (p : ℤ) + 30)) := by
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  set d := N / q with hd
  set a := 30 * p / q with ha
  set b := d / q with hb
  have hdivq : q * d = N := by
    rw [hd]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
  have hmod : (30 * p) % q = d % q := by
    rw [hd]
    have h := sum_div_mod_prime_of_mem_primeFactors N q hsqN hq
    rwa [hNM] at h
  have hA : q * a + (30 * p) % q = 30 * p := by
    rw [ha]
    exact Nat.div_add_mod (30 * p) q
  have hB : q * b + d % q = d := by
    rw [hb]
    exact Nat.div_add_mod d q
  have hqcast : (q : ℤ) * (d : ℤ) = (N : ℤ) := by
    have h := hdivq
    exact_mod_cast h
  have e1 : (q : ℤ) * (a : ℤ) = 30 * (p : ℤ) - (((30 * p) % q : ℕ) : ℤ) := by
    have h : ((30 * p : ℕ) : ℤ) = (q : ℤ) * (a : ℤ) + (((30 * p) % q : ℕ) : ℤ) := by
      have h0 := hA
      exact_mod_cast h0.symm
    have hc : ((30 * p : ℕ) : ℤ) = 30 * (p : ℤ) := by push_cast; ring
    linarith [h, hc]
  have e2 : (q : ℤ) * (b : ℤ) = (d : ℤ) - ((d % q : ℕ) : ℤ) := by
    have h : (d : ℤ) = (q : ℤ) * (b : ℤ) + ((d % q : ℕ) : ℤ) := by
      have h0 := hB
      exact_mod_cast h0.symm
    linarith [h]
  have hr : (((30 * p) % q : ℕ) : ℤ) = ((d % q : ℕ) : ℤ) := by rw [hmod]
  have h2 : (q : ℤ) * (b : ℤ) = (d : ℤ) - (((30 * p) % q : ℕ) : ℤ) := by
    rw [hr]
    exact e2
  have h3 : (q : ℤ) * ((a : ℤ) - (b : ℤ)) = 30 * (p : ℤ) - (d : ℤ) := by
    have hdist : (q : ℤ) * ((a : ℤ) - (b : ℤ))
        = (q : ℤ) * (a : ℤ) - (q : ℤ) * (b : ℤ) := by ring
    rw [hdist, e1, h2]
    ring
  have key : (q : ℤ) ^ 2 * ((a : ℤ) - (b : ℤ)) = 30 * (p : ℤ) * (q : ℤ) - (N : ℤ) := by
    calc (q : ℤ) ^ 2 * ((a : ℤ) - (b : ℤ))
        = (q : ℤ) * ((q : ℤ) * ((a : ℤ) - (b : ℤ))) := by ring
      _ = (q : ℤ) * (30 * (p : ℤ) - (d : ℤ)) := by rw [h3]
      _ = 30 * (p : ℤ) * (q : ℤ) - (q : ℤ) * (d : ℤ) := by ring
      _ = 30 * (p : ℤ) * (q : ℤ) - (N : ℤ) := by rw [hqcast]
  refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
  have hNz : (N : ℤ) = 31 * (p : ℤ) + 30 := by
    rw [hN]
    push_cast
    ring
  rw [hNz] at key
  exact key.symm
