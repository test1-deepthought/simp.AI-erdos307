-- product-lift coprime invariant

-- simp.AI include begin: cycle_coprime_of_squarefree sha256=19ce0bc421dc47ddad26a51b27f9a28c711931db355e904d47daa09a681e652c
-- coprimality is forced by the two cycle equations plus squarefreeness of one side

-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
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

theorem cycle_congruence_mod_prime (M N p : ℕ) (hM : Squarefree M)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q) (hp : p ∈ M.primeFactors) :
    N % p = (M / p) % p := by
  rw [hMN]
  exact sum_div_mod_prime_of_mem_primeFactors M p hM hp
-- simp.AI include end: cycle_congruence_mod_prime
theorem cycle_coprime_of_squarefree (M N : ℕ) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : Nat.Coprime M N := by
  by_contra h
  have hg : Nat.gcd M N ≠ 1 := fun h1 => h (Nat.coprime_iff_gcd_eq_one.mpr h1)
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpM : p ∣ M := dvd_trans hpg (Nat.gcd_dvd_left M N)
  have hpN : p ∣ N := dvd_trans hpg (Nat.gcd_dvd_right M N)
  have hmemN : p ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpN, hsqN.ne_zero⟩
  have hcong : M % p = (N / p) % p := cycle_congruence_mod_prime N M p hsqN hNM.symm hmemN
  have hdvd : p ∣ N / p := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← hcong]
    exact Nat.mod_eq_zero_of_dvd hpM
  have hsq : p * p ∣ N := by
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have hsplit : N = p * (N / p) := (Nat.mul_div_cancel' hpN).symm
    rw [hsplit, hk, mul_assoc]
  exact (Nat.squarefree_iff_prime_squarefree.mp hsqN) p hp hsq
-- simp.AI include end: cycle_coprime_of_squarefree

theorem cycle_product_lift_coprime (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    Nat.Coprime (M * N) (M ^ 2 + N ^ 2) := by
  have hcop : Nat.Coprime M N := cycle_coprime_of_squarefree M N hsqN hMN hNM
  have hMside : Nat.Coprime M (M ^ 2 + N ^ 2) := by
    have hcopN2 : Nat.Coprime M (N ^ 2) := hcop.pow_right 2
    have hdM2 : M ∣ M ^ 2 := ⟨M, by ring⟩
    have hd1 : Nat.gcd M (M ^ 2 + N ^ 2) = 1 := by
      have hdvd : Nat.gcd M (M ^ 2 + N ^ 2) ∣ Nat.gcd M (N ^ 2) := by
        apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        have hS : Nat.gcd M (M ^ 2 + N ^ 2) ∣ M ^ 2 + N ^ 2 := Nat.gcd_dvd_right _ _
        have h2 : Nat.gcd M (M ^ 2 + N ^ 2) ∣ M ^ 2 :=
          dvd_trans (Nat.gcd_dvd_left _ _) hdM2
        have := Nat.dvd_sub hS h2
        simpa [Nat.add_sub_cancel_left] using this
      rw [hcopN2.gcd_eq_one] at hdvd
      exact Nat.dvd_one.mp hdvd
    exact Nat.coprime_iff_gcd_eq_one.mpr hd1
  have hNside : Nat.Coprime N (M ^ 2 + N ^ 2) := by
    have hcopM2 : Nat.Coprime N (M ^ 2) := hcop.symm.pow_right 2
    have hdN2 : N ∣ N ^ 2 := ⟨N, by ring⟩
    have hd1 : Nat.gcd N (M ^ 2 + N ^ 2) = 1 := by
      have hdvd : Nat.gcd N (M ^ 2 + N ^ 2) ∣ Nat.gcd N (M ^ 2) := by
        apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        have hS : Nat.gcd N (M ^ 2 + N ^ 2) ∣ M ^ 2 + N ^ 2 := Nat.gcd_dvd_right _ _
        have h2 : Nat.gcd N (M ^ 2 + N ^ 2) ∣ N ^ 2 :=
          dvd_trans (Nat.gcd_dvd_left _ _) hdN2
        have := Nat.dvd_sub hS h2
        simpa using this
      rw [hcopM2.gcd_eq_one] at hdvd
      exact Nat.dvd_one.mp hdvd
    exact Nat.coprime_iff_gcd_eq_one.mpr hd1
  exact Nat.Coprime.mul_left hMside hNside
