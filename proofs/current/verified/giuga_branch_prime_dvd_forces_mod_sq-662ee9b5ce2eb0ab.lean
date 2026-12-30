theorem not_sq_dvd_of_squarefree (N s : ℕ) (hsq : Squarefree N) (hs : 2 ≤ s) : ¬ (s ^ 2 ∣ N) := by
  intro hdvd
  have hss : s * s ∣ N := by simpa [pow_two] using hdvd
  have hunit : IsUnit s := hsq s hss
  have hs1 : s = 1 := by simpa using hunit
  omega

theorem giuga_prime_dvd_cofactor_plus_four (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hp : p ∈ M.primeFactors)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    p ∣ (M / p + 4) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hMxp : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
  set T := ∑ q ∈ M.primeFactors.erase p, M / q with hTdef
  have hsplit : M / p + T = 2 * M - 4 := by
    rw [hTdef]
    rw [Finset.add_sum_erase M.primeFactors (fun q => M / q) hp]
    exact h
  have hT_dvd : p ∣ T := by
    rw [hTdef]
    apply Finset.dvd_sum
    intro q hq
    have hqmem : q ∈ M.primeFactors := Finset.mem_of_mem_erase hq
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hqmem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hqmem).2.1
    have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hcop : Nat.Coprime q p := (Nat.coprime_primes hq_prime hp_prime).mpr hqne
    have hqX : q ∣ M / p := by
      have hmul : q ∣ p * (M / p) := by rw [hMxp]; exact hq_dvd
      exact hcop.dvd_of_dvd_mul_left hmul
    refine ⟨(M / p) / q, ?_⟩
    conv_lhs => rw [← hMxp]
    exact Nat.mul_div_assoc p hqX
  have hp_2M : p ∣ 2 * M := by
    obtain ⟨k, hk⟩ := hp_dvd
    exact ⟨2 * k, by rw [hk]; ring⟩
  have hsub : p ∣ (2 * M - T) := Nat.dvd_sub hp_2M hT_dvd
  have h4 : 2 * M - 4 + 4 = 2 * M := Nat.sub_add_cancel (show 4 ≤ 2 * M by omega)
  have haT : (M / p + 4) + T = 2 * M := by
    calc (M / p + 4) + T = (M / p + T) + 4 := by ring
      _ = (2 * M - 4) + 4 := by rw [hsplit]
      _ = 2 * M := h4
  have heq2 : M / p + 4 = 2 * M - T := by
    rw [← haT, Nat.add_sub_cancel_right]
  rw [heq2]
  exact hsub

theorem giuga_prime_dvd_cofactor_add_four (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    ∀ p ∈ M.primeFactors, p ∣ (M / p + 4) := by
  intro p hp
  exact giuga_prime_dvd_cofactor_plus_four M p hM hsq hp hderiv

theorem giuga_branch_prime_dvd_forces_mod_sq (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) (hp : p ∈ M.primeFactors)
    (hp5 : 5 ≤ p) :
    M % (p * p) = p * (p - 4) := by
  have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hMq : p * (M / p) = M := Nat.mul_div_cancel' hdvd
  have hco : p ∣ M / p + 4 := giuga_prime_dvd_cofactor_add_four M hsq hM hderiv p hp
  have hnsq : ¬ (p ^ 2 ∣ M) := not_sq_dvd_of_squarefree M p hsq (by omega)
  set q := M / p with hqdef
  have hndvd : ¬ (p ∣ q) := by
    intro h
    apply hnsq
    rcases h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [pow_two, ← hMq, hk]
    ring
  set t := p * (q / p) with htdef
  have hqrepr : t + q % p = q := by
    rw [htdef]
    exact Nat.div_add_mod q p
  have hlt : q % p < p := Nat.mod_lt q (by omega)
  have hne : q % p ≠ 0 := by
    intro h0
    exact hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hsum : q + 4 = t + (q % p + 4) := by omega
  have hpt : p ∣ t := by
    rw [htdef]
    exact ⟨q / p, rfl⟩
  have hp4 : p ∣ q % p + 4 := by
    have h1 : p ∣ t + (q % p + 4) := by rw [← hsum]; exact hco
    have hsub : p ∣ t + (q % p + 4) - t := Nat.dvd_sub h1 hpt
    rwa [Nat.add_sub_cancel_left] at hsub
  rcases hp4 with ⟨k, hk⟩
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hk; omega
    · exact h
  have hklt : k < 2 := by nlinarith [hk, hlt, hkpos, hp5]
  have hk1 : k = 1 := by omega
  rw [hk1, Nat.mul_one] at hk
  have hr : q % p = p - 4 := by omega
  have hqeq : q = t + (p - 4) := by omega
  have hMform : M = p * (p - 4) + (q / p) * (p * p) := by
    have h1 : M = p * q := by rw [← hMq, hqdef]
    rw [hqeq, htdef] at h1
    rw [h1]
    ring
  have hlt2 : p * (p - 4) < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  rw [hMform, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]