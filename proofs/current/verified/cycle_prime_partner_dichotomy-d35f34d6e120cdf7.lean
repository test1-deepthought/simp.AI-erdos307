-- deps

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
theorem cycle_prime_partner_dichotomy (M N q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqN : Squarefree N) (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hq : q ∈ N.primeFactors) : N / q + q ≤ M ∨ M + q ≤ N / q := by
  have hmod : M % q = (N / q) % q := cycle_congruence_mod_prime N M q hsqN hNM.symm hq
  have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hNq : N = q * (N / q) := (Nat.mul_div_cancel' hqdvd).symm
  have hne : M ≠ N / q := by
    intro h
    have hMdvd : M ∣ N := ⟨q, by rw [hNq, h, mul_comm]⟩
    have h1 : M = 1 := hcop.eq_one_of_dvd hMdvd
    omega
  rcases lt_or_ge M (N / q) with hlt | hge
  · have hd : q ∣ N / q - M := (Nat.modEq_iff_dvd' hlt.le).mp hmod
    have hpos : 0 < N / q - M := by omega
    have := Nat.le_of_dvd hpos hd
    exact Or.inr (by omega)
  · have hd : q ∣ M - N / q := (Nat.modEq_iff_dvd' hge).mp hmod.symm
    rcases Nat.eq_or_lt_of_le hge with heq | hlt'
    · exact absurd heq.symm hne
    · have hpos : 0 < M - N / q := by omega
      have := Nat.le_of_dvd hpos hd
      exact Or.inl (by omega)
