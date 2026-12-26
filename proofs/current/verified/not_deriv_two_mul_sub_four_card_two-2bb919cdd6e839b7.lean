-- assembly: dependencies first

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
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
-- simp.AI include end: sum_div_mod_prime_of_mem_primeFactors

-- simp.AI include begin: dvd_div_add_four_of_deriv_eq_two_mul_sub_four sha256=185f53dfa856e36891b512ad466b9732eb00a9e9f0d6178feb9a6fdc0146d5b4
-- assembly: include the congruence lemma first

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
theorem dvd_div_add_four_of_deriv_eq_two_mul_sub_four (M p : ℕ)
    (hsq : Squarefree M) (hp : p ∈ M.primeFactors) (hM2 : 2 ≤ M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : p ∣ M / p + 4 := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hpp.two_le
  have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have h4 : 4 ≤ 2 * M := by omega
  have h1 : (2 * M - 4) % p = (M / p) % p := by
    rw [← h]
    exact sum_div_mod_prime_of_mem_primeFactors M p hsq hp
  have h2M : (2 * M) % p = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hdvd 2)
  have h3 : (2 * M - 4 + 4) % p = 0 := by
    rw [Nat.sub_add_cancel h4]; exact h2M
  have step : (M / p + 4) % p = ((2 * M - 4) + 4) % p := by
    rw [Nat.add_mod (M / p) 4 p, Nat.add_mod (2 * M - 4) 4 p, h1]
  have hfin : (M / p + 4) % p = 0 := step.trans h3
  exact Nat.dvd_of_mod_eq_zero hfin
-- simp.AI include end: dvd_div_add_four_of_deriv_eq_two_mul_sub_four
theorem not_deriv_two_mul_sub_four_card_two (M : ℕ) (hsq : Squarefree M)
    (hodd : Odd M) (hcard : M.primeFactors.card = 2) :
    (∑ p ∈ M.primeFactors, M / p) ≠ 2 * M - 4 := by
  intro h
  obtain ⟨r, s, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hrP : r ∈ M.primeFactors := by rw [hset]; simp
  have hsP : s ∈ M.primeFactors := by rw [hset]; simp
  have hr : Nat.Prime r := Nat.prime_of_mem_primeFactors hrP
  have hs : Nat.Prime s := Nat.prime_of_mem_primeFactors hsP
  have hprod : M = r * s := by
    have h1 : ∏ p ∈ M.primeFactors, p = M := Nat.prod_primeFactors_of_squarefree hsq
    rw [hset, Finset.prod_pair hne] at h1
    exact h1.symm
  have hr2 : 3 ≤ r := by
    have : r ≠ 2 := by
      intro hr2
      have h2mem : (2 : ℕ) ∈ M.primeFactors := by rw [hset]; simp [hr2]
      have h2dvd : 2 ∣ M := Nat.dvd_of_mem_primeFactors h2mem
      obtain ⟨c, hc⟩ := h2dvd
      obtain ⟨k, hk⟩ := hodd
      omega
    have := hr.two_le
    omega
  have hs2 : 3 ≤ s := by
    have : s ≠ 2 := by
      intro hs2
      have h2mem : (2 : ℕ) ∈ M.primeFactors := by rw [hset]; simp [hs2]
      have h2dvd : 2 ∣ M := Nat.dvd_of_mem_primeFactors h2mem
      obtain ⟨c, hc⟩ := h2dvd
      obtain ⟨k, hk⟩ := hodd
      omega
    have := hs.two_le
    omega
  have hM2 : 2 ≤ M := by
    rw [hprod]
    have h1 : 1 * s ≤ r * s := Nat.mul_le_mul_right s (by omega : 1 ≤ r)
    omega
  -- the two congruences
  have hdivr : M / r = s := by
    rw [hprod, Nat.mul_comm, Nat.mul_div_cancel _ hr.pos]
  have hdivs : M / s = r := by
    rw [hprod, Nat.mul_div_cancel _ hs.pos]
  have hcr : r ∣ M / r + 4 :=
    dvd_div_add_four_of_deriv_eq_two_mul_sub_four M r hsq hrP hM2 h
  have hcs : s ∣ M / s + 4 :=
    dvd_div_add_four_of_deriv_eq_two_mul_sub_four M s hsq hsP hM2 h
  rw [hdivr] at hcr
  rw [hdivs] at hcs
  -- two distinct odd primes never satisfy r | s + 4 and s | r + 4
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- r < s : s = r + 4, then r | 8
    have hse : s = r + 4 := by
      obtain ⟨k, hk⟩ := hcs
      have hk0 : k ≠ 0 := by
        intro h0; rw [h0, Nat.mul_zero] at hk; omega
      have hk1 : k = 1 := by
        by_contra hk1
        have hk2 : 2 ≤ k := by omega
        have : s * 2 ≤ s * k := Nat.mul_le_mul_left s hk2
        omega
      rw [hk, hk1, Nat.mul_one]
    have h8 : r ∣ 8 := by
      obtain ⟨c, hc⟩ := hcr
      rw [hse] at hc
      refine ⟨c - 1, ?_⟩
      have hc1 : 1 ≤ c := by
        by_contra hc0
        have : c = 0 := by omega
        rw [this, Nat.mul_zero] at hc
        omega
      rw [Nat.mul_sub_left_distrib r c 1, Nat.mul_one, ← hc]
      omega
    have hpow : r ∣ 2 ^ 3 := by simpa using h8
    have h2dvd : r ∣ 2 := hr.dvd_of_dvd_pow hpow
    have := (Nat.dvd_prime Nat.prime_two).mp h2dvd
    omega
  · -- s < r : r = s + 4, then s | 8
    have hre : r = s + 4 := by
      obtain ⟨k, hk⟩ := hcr
      have hk0 : k ≠ 0 := by
        intro h0; rw [h0, Nat.mul_zero] at hk; omega
      have hk1 : k = 1 := by
        by_contra hk1
        have hk2 : 2 ≤ k := by omega
        have : r * 2 ≤ r * k := Nat.mul_le_mul_left r hk2
        omega
      rw [hk, hk1, Nat.mul_one]
    have h8 : s ∣ 8 := by
      obtain ⟨c, hc⟩ := hcs
      rw [hre] at hc
      refine ⟨c - 1, ?_⟩
      have hc1 : 1 ≤ c := by
        by_contra hc0
        have : c = 0 := by omega
        rw [this, Nat.mul_zero] at hc
        omega
      rw [Nat.mul_sub_left_distrib s c 1, Nat.mul_one, ← hc]
      omega
    have hpow : s ∣ 2 ^ 3 := by simpa using h8
    have h2dvd : s ∣ 2 := hs.dvd_of_dvd_pow hpow
    have := (Nat.dvd_prime Nat.prime_two).mp h2dvd
    omega
