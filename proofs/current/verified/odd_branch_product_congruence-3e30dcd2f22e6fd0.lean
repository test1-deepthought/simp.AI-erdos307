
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

theorem two_element_odd_congruence (M N q1 q2 p : ℕ) (hM2 : 2 ≤ M) (hN2 : 2 ≤ N)
    (hsqM : Squarefree M) (hM : M = q1 + q2) (hN : N = q1 * q2)
    (hp : p ∈ M.primeFactors) (hNM : (∑ q ∈ M.primeFactors, M / q) = N) :
    p ∣ q2 * q2 + M / p := by
  have hcong : N % p = (M / p) % p :=
    cycle_congruence_mod_prime M N p hsqM hNM.symm hp
  have hpn : p ∣ q1 + q2 := by
    rw [← hM]
    exact Nat.dvd_of_mem_primeFactors hp
  have h2 : (q1 * q2) % p = (M / p) % p := by
    rw [← hN]
    exact hcong
  have hsum : q1 * q2 + q2 * q2 = q2 * (q1 + q2) := by
    rw [Nat.mul_add, Nat.mul_comm q2 q1]
  have hzero : (q1 * q2 + q2 * q2) % p = 0 := by
    rw [hsum]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hpn q2)
  have hadd : (q1 * q2 + q2 * q2) % p = (M / p + q2 * q2) % p := by
    rw [Nat.add_mod (q1 * q2) (q2 * q2) p, Nat.add_mod (M / p) (q2 * q2) p, h2]
  have hfin : (M / p + q2 * q2) % p = 0 := by
    rw [← hadd]
    exact hzero
  have hcomm : M / p + q2 * q2 = q2 * q2 + M / p := Nat.add_comm _ _
  rw [hcomm] at hfin
  exact Nat.dvd_of_mod_eq_zero hfin

theorem odd_branch_product_congruence (M N q1 q2 : ℕ) (hM2 : 2 ≤ M) (hN2 : 2 ≤ N)
    (hsqM : Squarefree M) (hM : M = q1 + q2) (hN : N = q1 * q2)
    (hNM : (∑ q ∈ M.primeFactors, M / q) = N)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2) :
    (∑ q ∈ M.primeFactors, M / q) = N ∧ M ∣ ∏ p ∈ M.primeFactors, (q2 * q2 + M / p) := by
  refine ⟨hNM, ?_⟩
  have hMne : M ≠ 0 := by omega
  have hstep : ∀ p ∈ M.primeFactors, p ∣ q2 * q2 + M / p := fun p hp =>
    two_element_odd_congruence M N q1 q2 p hM2 hN2 hsqM hM hN hp hNM
  have hprod_dvd : (∏ p ∈ M.primeFactors, p) ∣ ∏ p ∈ M.primeFactors, (q2 * q2 + M / p) :=
    Finset.prod_dvd_prod_of_dvd _ _ hstep
  have hMprod : ∏ p ∈ M.primeFactors, p = M := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hMne]
    exact Finset.prod_congr rfl (fun p hp => by
      rw [Nat.factorization_eq_one_of_squarefree hsqM (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp), pow_one])
  rwa [hMprod] at hprod_dvd
