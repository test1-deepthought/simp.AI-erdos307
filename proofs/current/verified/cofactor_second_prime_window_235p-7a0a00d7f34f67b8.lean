-- placeholder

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

-- simp.AI include begin: cofactor_second_prime_235p_int sha256=ff23bff2253c216c9996c6d1f90d7d6ef2d184ee8bc8a7449577df9b778fc29a
-- placeholder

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

theorem cofactor_second_prime_235p_int (p N s q : ℕ) (hN : N = 31 * p + 30) (hsq : Squarefree N) (hderiv : ∑ r ∈ N.primeFactors, N / r = 30 * p) (hs : s ∈ N.primeFactors) (hq : q ∈ N.primeFactors) (hne : s ≠ q) : (q : ℤ) ∣ 30 * (p : ℤ) - ((N / q : ℕ) : ℤ) ∧ (s : ℤ) ∣ 30 * (p : ℤ) - ((N / s : ℕ) : ℤ) ∧ ((q : ℤ) * (s : ℤ)) ∣ (30 * (p : ℤ) - ((N / q : ℕ) : ℤ)) * (30 * (p : ℤ) - ((N / s : ℕ) : ℤ)) := by
  have hqZ : (q : ℤ) ∣ (30 * (p : ℤ) - ((N / q : ℕ) : ℤ)) :=
    cofactor_congruence_235p p N q hN hsq hq hderiv
  have hsZ : (s : ℤ) ∣ (30 * (p : ℤ) - ((N / s : ℕ) : ℤ)) :=
    cofactor_congruence_235p p N s hN hsq hs hderiv
  have hprod : ((q : ℤ) * (s : ℤ)) ∣
      (30 * (p : ℤ) - ((N / q : ℕ) : ℤ)) * (30 * (p : ℤ) - ((N / s : ℕ) : ℤ)) := by
    rcases hqZ with ⟨a, ha⟩
    rcases hsZ with ⟨b, hb⟩
    exact ⟨a * b, by rw [ha, hb]; ring⟩
  exact ⟨hqZ, hsZ, hprod⟩
-- simp.AI include end: cofactor_second_prime_235p_int

-- simp.AI include begin: cofactor_235p_pos sha256=621757a57ec37dd9aad861625d3c65ac12199c174cf7da7fe5f8df9d16662dc8
theorem cofactor_235p_pos (p N r : ℕ) (hp7 : 7 ≤ p) (hN : N = 31 * p + 30) (hr7 : 7 ≤ r) : 0 < 30 * p - N / r := by
  have hlt : N < r * (30 * p) := by
    rw [hN]
    nlinarith
  have hdiv : N / r < 30 * p := Nat.div_lt_of_lt_mul hlt
  exact Nat.sub_pos_of_lt hdiv
-- simp.AI include end: cofactor_235p_pos
theorem cofactor_second_prime_window_235p (p N r s : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) (hr : r ∈ N.primeFactors) (hs : s ∈ N.primeFactors) (hmin : ∀ q ∈ N.primeFactors, r ≤ q) : 0 < 30 * p - N / s ∧ 0 < 30 * p - N / r ∧ 30 * p - N / s < 30 * p ∧ 30 * p - N / r < 30 * p ∧ (r * s) ∣ (30 * p - N / s) * (30 * p - N / r) := by
  have hs7 : 7 ≤ s := primeFactors_235p_ge_seven p N s hp hp7 hN hs
  have hr7 : 7 ≤ r := primeFactors_235p_ge_seven p N r hp hp7 hN hr
  have hposS : 0 < 30 * p - N / s := cofactor_235p_pos p N s hp7 hN hs7
  have hposR : 0 < 30 * p - N / r := cofactor_235p_pos p N r hp7 hN hr7
  have hdvdS : s ∣ N := Nat.dvd_of_mem_primeFactors hs
  have hdvdR : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have hNpos : 0 < N := by omega
  have hsle : s ≤ N := Nat.le_of_dvd hNpos hdvdS
  have hrle : r ≤ N := Nat.le_of_dvd hNpos hdvdR
  have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hdvdS hNpos
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hdvdR hNpos
  have hdivSpos : 0 < N / s := Nat.div_pos hsle hs0
  have hdivRpos : 0 < N / r := Nat.div_pos hrle hr0
  have hupS : 30 * p - N / s < 30 * p := by omega
  have hupR : 30 * p - N / r < 30 * p := by omega
  have hrz : (r : ℤ) ∣ 30 * (p : ℤ) - ((N / r : ℕ) : ℤ) :=
    cofactor_congruence_235p p N r hN hsq hr hderiv
  have hsz : (s : ℤ) ∣ 30 * (p : ℤ) - ((N / s : ℕ) : ℤ) :=
    cofactor_congruence_235p p N s hN hsq hs hderiv
  have hInt : ((r * s : ℕ) : ℤ) ∣ (((30 * p - N / s) * (30 * p - N / r) : ℕ) : ℤ) := by
    rcases hrz with ⟨a, ha⟩
    rcases hsz with ⟨b, hb⟩
    have hleS : N / s ≤ 30 * p := by omega
    have hleR : N / r ≤ 30 * p := by omega
    have hcastS : ((30 * p - N / s : ℕ) : ℤ) = 30 * (p : ℤ) - ((N / s : ℕ) : ℤ) := by
      rw [Nat.cast_sub hleS]
      push_cast
      ring
    have hcastR : ((30 * p - N / r : ℕ) : ℤ) = 30 * (p : ℤ) - ((N / r : ℕ) : ℤ) := by
      rw [Nat.cast_sub hleR]
      push_cast
      ring
    refine ⟨b * a, ?_⟩
    push_cast
    rw [hcastS, hcastR, hb, ha]
    ring
  have hNat : (r * s) ∣ (30 * p - N / s) * (30 * p - N / r) := by
    exact_mod_cast hInt
  exact ⟨hposS, hposR, hupS, hupR, hNat⟩