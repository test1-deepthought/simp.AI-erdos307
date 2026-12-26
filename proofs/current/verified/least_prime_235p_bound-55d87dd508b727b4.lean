-- placeholder

-- simp.AI include begin: cycle_235p_sq_congruence sha256=88ea893d762dc68eef76927f0871dfb2b591585e6ea8bd0b364e978ab3a9f310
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
-- simp.AI include end: cycle_235p_sq_congruence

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

theorem least_prime_235p_bound (p N q : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ r ∈ N.primeFactors, N / r) = 30 * p) (hq : q ∈ N.primeFactors) :
    q ≤ 30 * p := by
  have h7 : 7 ≤ q := primeFactors_235p_ge_seven p N q hp hp7 hN hq
  have hdvd : ((q : ℤ) ^ 2) ∣ (30 * (p : ℤ) * (q : ℤ) - (31 * (p : ℤ) + 30)) :=
    cycle_235p_sq_congruence p N q hN hsq hq hderiv
  have hp' : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp7
  have hq' : (7 : ℤ) ≤ (q : ℤ) := by exact_mod_cast h7
  have hpos : (0 : ℤ) < 30 * (p : ℤ) * (q : ℤ) - (31 * (p : ℤ) + 30) := by nlinarith
  have hle : (q : ℤ) ^ 2 ≤ 30 * (p : ℤ) * (q : ℤ) - (31 * (p : ℤ) + 30) :=
    Int.le_of_dvd hpos hdvd
  have hqpos : (0 : ℤ) < (q : ℤ) := by linarith
  have h2 : (q : ℤ) ^ 2 ≤ 30 * (p : ℤ) * (q : ℤ) := by nlinarith
  have h3 : (q : ℤ) ≤ 30 * (p : ℤ) := by nlinarith
  exact_mod_cast h3
