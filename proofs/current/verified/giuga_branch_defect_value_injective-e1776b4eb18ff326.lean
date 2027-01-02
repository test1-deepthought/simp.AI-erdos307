-- simp.AI include begin: giuga_prime_dvd_cofactor_add_four sha256=132ba86bff4cebf54a85569c5ce730c58ee5344b09b1d443e92a150a4fbf10b9
-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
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
-- simp.AI include end: giuga_prime_dvd_cofactor_plus_four

theorem giuga_prime_dvd_cofactor_add_four (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    ∀ p ∈ M.primeFactors, p ∣ (M / p + 4) := by
  intro p hp
  exact giuga_prime_dvd_cofactor_plus_four M p hM hsq hp hderiv
-- simp.AI include end: giuga_prime_dvd_cofactor_add_four

theorem giuga_branch_defect_value_injective (M p q : ℕ)
    (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) (hq : q ∈ M.primeFactors)
    (heq : (M / p + 4) / p = (M / q + 4) / q) :
    p = q := by
  by_contra hne
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq
  have hdivp : p ∣ (M / p + 4) := by
    exact (giuga_prime_dvd_cofactor_add_four M hsq hM hderiv) p hp
  have hdivq : q ∣ (M / q + 4) := by
    exact (giuga_prime_dvd_cofactor_add_four M hsq hM hderiv) q hq
  let tp : ℕ := (M / p + 4) / p
  let tq : ℕ := (M / q + 4) / q
  have htpeq : tp = tq := by
    simpa [tp, tq] using heq
  have htp : p * tp = M / p + 4 := by
    have h := Nat.div_mul_cancel hdivp
    rw [Nat.mul_comm]
    simpa [tp] using h
  have htq : q * tq = M / q + 4 := by
    have h := Nat.div_mul_cancel hdivq
    rw [Nat.mul_comm]
    simpa [tq] using h
  have hmulp : p * (M / p) = M := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel hpM
  have hmulq : q * (M / q) = M := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel hqM
  have hpform : M + 4 * p = p ^ 2 * tp := by
    calc
      M + 4 * p = p * (M / p) + 4 * p := by rw [hmulp]
      _ = p * (M / p + 4) := by ring
      _ = p * (p * tp) := by rw [htp]
      _ = p ^ 2 * tp := by ring
  have hqform : M + 4 * q = q ^ 2 * tq := by
    calc
      M + 4 * q = q * (M / q) + 4 * q := by rw [hmulq]
      _ = q * (M / q + 4) := by ring
      _ = q * (q * tq) := by rw [htq]
      _ = q ^ 2 * tq := by ring
  have hpformZ : (M : ℤ) + 4 * (p : ℤ) = (p : ℤ) ^ 2 * (tp : ℤ) := by
    exact_mod_cast hpform
  have htpeqZ : (tp : ℤ) = (tq : ℤ) := by
    exact_mod_cast htpeq
  have hqformZ_tq : (M : ℤ) + 4 * (q : ℤ) = (q : ℤ) ^ 2 * (tq : ℤ) := by
    exact_mod_cast hqform
  have hqformZ : (M : ℤ) + 4 * (q : ℤ) = (q : ℤ) ^ 2 * (tp : ℤ) := by
    rw [htpeqZ]
    exact hqformZ_tq
  have hsubZ : ((p : ℤ) ^ 2 - (q : ℤ) ^ 2) * (tp : ℤ)
      = 4 * ((p : ℤ) - (q : ℤ)) := by
    nlinarith [hpformZ, hqformZ]
  have hfac : ((p : ℤ) - (q : ℤ))
      * (((p : ℤ) + (q : ℤ)) * (tp : ℤ) - 4) = 0 := by
    have hsquare : (p : ℤ) ^ 2 - (q : ℤ) ^ 2
        = ((p : ℤ) - (q : ℤ)) * ((p : ℤ) + (q : ℤ)) := by ring
    nlinarith [hsubZ, hsquare]
  have hneZ : (p : ℤ) - (q : ℤ) ≠ 0 := by
    intro hz
    have hpqZ : (p : ℤ) = (q : ℤ) := by linarith
    apply hne
    exact_mod_cast hpqZ
  have hsecond : ((p : ℤ) + (q : ℤ)) * (tp : ℤ) - 4 = 0 := by
    rcases mul_eq_zero.mp hfac with hz | hz
    · exact False.elim (hneZ hz)
    · exact hz
  have hsum : ((p : ℤ) + (q : ℤ)) * (tp : ℤ) = 4 := by linarith
  have hp2Z : (2 : ℤ) ≤ (p : ℤ) := by
    exact_mod_cast hpprime.two_le
  have hq2Z : (2 : ℤ) ≤ (q : ℤ) := by
    exact_mod_cast hqprime.two_le
  have hnePQZ : (p : ℤ) ≠ (q : ℤ) := by
    exact_mod_cast hne
  have hsumge : (5 : ℤ) ≤ (p : ℤ) + (q : ℤ) := by omega
  have htpgeNat : 1 ≤ tp := by
    by_contra h0
    have hlt : tp < 1 := Nat.lt_of_not_ge h0
    have hz : tp = 0 := Nat.lt_one_iff.mp hlt
    rw [hz, Nat.mul_zero] at htp
    have hpos : 0 < M / p + 4 := by positivity
    exact (Nat.ne_of_gt hpos) htp.symm
  have htpge : (1 : ℤ) ≤ (tp : ℤ) := by
    exact_mod_cast htpgeNat
  nlinarith [hsum, hsumge, htpge]
