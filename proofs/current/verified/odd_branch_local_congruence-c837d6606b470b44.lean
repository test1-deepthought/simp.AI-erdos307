-- placeholder-free source below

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

-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
theorem cycle_congruence_mod_prime (M N p : ℕ) (hM : Squarefree M)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q) (hp : p ∈ M.primeFactors) :
    N % p = (M / p) % p := by
  rw [hMN]
  exact sum_div_mod_prime_of_mem_primeFactors M p hM hp
-- simp.AI include end: cycle_congruence_mod_prime
theorem odd_branch_local_congruence (M N q1 q2 p : ℕ) (hsqM : Squarefree M)
    (hMN : (∑ r ∈ M.primeFactors, M / r) = N) (hp : p ∈ M.primeFactors)
    (hM : M = q1 + q2) (hN : N = q1 * q2) :
    p ∣ q2 ^ 2 + M / p := by
  have hmod : (q1 * q2) % p = (M / p) % p := by
    rw [← hN]
    exact cycle_congruence_mod_prime M N p hsqM hMN.symm hp
  have hMsum : p ∣ q1 + q2 := by
    rw [← hM]
    exact Nat.dvd_of_mem_primeFactors hp
  have h1 : p ∣ q1 * q2 + q2 ^ 2 := by
    have heq : q1 * q2 + q2 ^ 2 = (q1 + q2) * q2 := by ring
    rw [heq]
    exact dvd_mul_of_dvd_left hMsum q2
  have hzero : (q1 * q2 + q2 ^ 2) % p = 0 := Nat.mod_eq_zero_of_dvd h1
  have hstep : (q1 * q2 + q2 ^ 2) % p = ((M / p) + q2 ^ 2) % p := by
    rw [Nat.add_mod (q1 * q2) (q2 ^ 2) p, Nat.add_mod (M / p) (q2 ^ 2) p, hmod]
  have hdvd : p ∣ (M / p) + q2 ^ 2 := Nat.dvd_of_mod_eq_zero (hstep.symm.trans hzero)
  simpa [Nat.add_comm] using hdvd
