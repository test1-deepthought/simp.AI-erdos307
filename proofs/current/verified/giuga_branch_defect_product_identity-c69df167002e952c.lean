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

theorem giuga_branch_local_congruence (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hp : p ∈ M.primeFactors)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    p ∣ M / p + 4 := by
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
  have hstep : (M / p + 4) % p = ((2 * M - 4) + 4) % p := by
    rw [Nat.add_mod (M / p) 4 p, Nat.add_mod (2 * M - 4) 4 p, h1]
  have hfin : (M / p + 4) % p = 0 := hstep.trans h3
  exact Nat.dvd_of_mod_eq_zero hfin

theorem giuga_branch_defect_product_identity (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∑ p ∈ M.primeFactors, p * ((M / p + 4) / p) * (p * ((M / p + 4) / p) - 4))
      = M * (∑ p ∈ M.primeFactors, (M / p + 4) / p) := by
  have hdvd : ∀ p ∈ M.primeFactors, p ∣ (M / p + 4) :=
    fun p hp => giuga_branch_local_congruence M p hM hsq hp h
  have hterm : ∀ p ∈ M.primeFactors,
      p * ((M / p + 4) / p) * (p * ((M / p + 4) / p) - 4)
        = M * ((M / p + 4) / p) := by
    intro p hp
    have hp_dvd_M : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hpc : p * ((M / p + 4) / p) = M / p + 4 := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel (hdvd p hp)
    have hMp : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd_M
    rw [hpc, Nat.add_sub_cancel]
    calc (M / p + 4) * (M / p)
        = (p * ((M / p + 4) / p)) * (M / p) := by rw [hpc]
      _ = (p * (M / p)) * ((M / p + 4) / p) := by ring
      _ = M * ((M / p + 4) / p) := by rw [hMp]
  calc (∑ p ∈ M.primeFactors, p * ((M / p + 4) / p) * (p * ((M / p + 4) / p) - 4))
      = ∑ p ∈ M.primeFactors, M * ((M / p + 4) / p) := Finset.sum_congr rfl hterm
    _ = M * (∑ p ∈ M.primeFactors, (M / p + 4) / p) := by rw [Finset.mul_sum]
