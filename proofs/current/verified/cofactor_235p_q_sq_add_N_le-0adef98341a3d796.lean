-- simp.AI include begin: cofactor_congruence_235p sha256=0ac8d944f33369c482dfdc93b9f24ef9bb3094939c96f63b1e941e6f041f7a39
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
-- simp.AI include end: cofactor_congruence_235p

-- simp.AI include begin: cofactor_235p_pos sha256=621757a57ec37dd9aad861625d3c65ac12199c174cf7da7fe5f8df9d16662dc8
theorem cofactor_235p_pos (p N r : ℕ) (hp7 : 7 ≤ p) (hN : N = 31 * p + 30) (hr7 : 7 ≤ r) : 0 < 30 * p - N / r := by
  have hlt : N < r * (30 * p) := by
    rw [hN]
    nlinarith
  have hdiv : N / r < 30 * p := Nat.div_lt_of_lt_mul hlt
  exact Nat.sub_pos_of_lt hdiv
-- simp.AI include end: cofactor_235p_pos

theorem cofactor_235p_q_sq_add_N_le (p N q : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ r ∈ N.primeFactors, N / r) = 30 * p)
    (hq : q ∈ N.primeFactors) (hq7 : 7 ≤ q) : q ^ 2 + N ≤ 30 * p * q := by
  have hpos : 0 < 30 * p - N / q := cofactor_235p_pos p N q hp7 hN hq7
  have hint : (q : ℤ) ∣ (30 * (p : ℤ) - ((N / q : ℕ) : ℤ)) :=
    cofactor_congruence_235p p N q hN hsq hq hderiv
  have hcast : ((30 * p - N / q : ℕ) : ℤ) = 30 * (p : ℤ) - ((N / q : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : N / q ≤ 30 * p)]
    push_cast
    ring
  have hdvd : q ∣ 30 * p - N / q := by
    have h2 : (q : ℤ) ∣ ((30 * p - N / q : ℕ) : ℤ) := by
      rw [hcast]
      exact hint
    exact Int.natCast_dvd_natCast.mp h2
  have hqle : q ≤ 30 * p - N / q := Nat.le_of_dvd hpos hdvd
  have hdiv : q * (N / q) = N := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
  have hmul : q * q ≤ q * (30 * p - N / q) := Nat.mul_le_mul_left q hqle
  have hdist : q * (30 * p - N / q) = 30 * p * q - N := by
    rw [Nat.mul_sub_left_distrib, hdiv, mul_comm q (30 * p)]
  have h1 : q * q ≤ 30 * p * q - N := by
    rw [← hdist]
    exact hmul
  have h2 : N ≤ 30 * p * q := by
    have hlt : N / q < 30 * p := by omega
    have h3 : q * (N / q) ≤ q * (30 * p) := Nat.mul_le_mul_left q (le_of_lt hlt)
    rw [hdiv] at h3
    simpa [mul_comm] using h3
  rw [sq]
  omega
