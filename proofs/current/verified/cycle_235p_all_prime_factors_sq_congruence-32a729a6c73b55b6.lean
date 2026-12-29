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

theorem cycle_235p_all_prime_factors_sq_congruence (p N q : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ r ∈ N.primeFactors, N / r) = 30 * p)
    (hq : q ∈ N.primeFactors) :
    q ^ 2 ∣ 31 * N + 900 * q := by
  have hmod : (30 * p) % q = (N / q) % q := by
    rw [← hderiv]
    exact sum_div_mod_prime_of_mem_primeFactors N q hsq hq
  have hqd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hkey : q ∣ 31 * (N / q) + 900 := by
    have h1 : (N / q) ≡ 30 * p [MOD q] := by
      rw [Nat.ModEq]; exact hmod.symm
    have h2 : 31 * (N / q) ≡ 31 * (30 * p) [MOD q] := (Nat.ModEq.refl 31).mul h1
    have h4 : 31 * (N / q) + 900 ≡ 31 * (30 * p) + 900 [MOD q] := h2.add (Nat.ModEq.refl 900)
    have h5 : 31 * (30 * p) + 900 = 30 * N := by omega
    have h6 : q ∣ 30 * N := dvd_mul_of_dvd_right hqd 30
    have h7 : 31 * (30 * p) + 900 ≡ 0 [MOD q] := by
      rw [h5]
      show (30 * N) % q = 0 % q
      rw [Nat.mod_eq_zero_of_dvd h6]
      simp
    have h8 : 31 * (N / q) + 900 ≡ 0 [MOD q] := h4.trans h7
    rw [Nat.ModEq] at h8
    exact Nat.dvd_of_mod_eq_zero (by simpa using h8)
  have hmul : q * (31 * (N / q) + 900) = 31 * N + 900 * q := by
    have hNq : q * (N / q) = N := by
      rw [mul_comm]; exact Nat.div_mul_cancel hqd
    calc q * (31 * (N / q) + 900)
        = 31 * (q * (N / q)) + 900 * q := by ring
      _ = 31 * N + 900 * q := by rw [hNq]
  rw [pow_two, ← hmul]
  exact mul_dvd_mul_left q hkey
