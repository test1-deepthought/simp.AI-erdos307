-- cofactor sieve sum-of-squares constraint

-- simp.AI include begin: cofactor_235p_q_sq_add_N_le sha256=0adef98341a3d7967a77baa9f8d178830b379129ed1363049e162b4583767f5f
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
-- simp.AI include end: cofactor_235p_q_sq_add_N_le

-- simp.AI include begin: primeFactors_235p_ge_seven sha256=982f04bf7f8924319035c29d522cdbf5af65c7bf861ca08647a5c0dfb4fce64d
theorem primeFactors_235p_ge_seven (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30) (hr : r ∈ N.primeFactors) : 7 ≤ r := by
  have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  rw [hN] at hrd
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hn2 : ¬ (2 : ℕ) ∣ 31 * p + 30 := by
    intro h
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨c, hc⟩ := h
    omega
  have hn3 : ¬ (3 : ℕ) ∣ 31 * p + 30 := by
    intro h
    have h3p : (3 : ℕ) ∣ p := by omega
    have hpe : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
    omega
  have hn5 : ¬ (5 : ℕ) ∣ 31 * p + 30 := by
    intro h
    have h5p : (5 : ℕ) ∣ p := by omega
    have hpe : p = 5 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h5p).symm
    omega
  have h2 : r ≠ 2 := fun h => hn2 (by rw [h] at hrd; exact hrd)
  have h3 : r ≠ 3 := fun h => hn3 (by rw [h] at hrd; exact hrd)
  have h5 : r ≠ 5 := fun h => hn5 (by rw [h] at hrd; exact hrd)
  have h4 : r ≠ 4 := by
    intro h
    rw [h] at hrp
    exact absurd hrp (by decide)
  have h6 : r ≠ 6 := by
    intro h
    rw [h] at hrp
    exact absurd hrp (by decide)
  have hle : 2 ≤ r := hrp.two_le
  omega
-- simp.AI include end: primeFactors_235p_ge_seven

theorem cofactor_sieve_sum_sq_alt_235p (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ r ∈ N.primeFactors, N / r) = 30 * p) :
    (N.primeFactors.card - 1) * N
      ≤ 30 * p * (∑ q ∈ N.primeFactors, q) - ∑ q ∈ N.primeFactors, q ^ 2 := by
  classical
  have hq7 : ∀ q ∈ N.primeFactors, 7 ≤ q :=
    fun q hq => primeFactors_235p_ge_seven p N q hp hp7 hN hq
  have hpt : ∀ q ∈ N.primeFactors, q ^ 2 + N ≤ 30 * p * q :=
    fun q hq => cofactor_235p_q_sq_add_N_le p N q hp hp7 hsq hN hderiv hq (hq7 q hq)
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  simp only [Nat.cast_id] at hsum
  have hcard : 1 ≤ N.primeFactors.card := by
    by_contra h
    have h0 : N.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h0] at hderiv
    simp at hderiv
    omega
  have hcardN : N.primeFactors.card * N
      = (N.primeFactors.card - 1) * N + N := by
    cases hc : N.primeFactors.card with
    | zero => omega
    | succ k =>
      have hk : k + 1 - 1 = k := by omega
      rw [hk, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [hcardN] at hsum
  omega
