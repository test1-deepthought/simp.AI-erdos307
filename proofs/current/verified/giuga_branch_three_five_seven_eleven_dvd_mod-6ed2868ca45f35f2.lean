-- composed source for giuga_branch_three_five_seven_eleven_dvd_mod

-- simp.AI include begin: giuga_branch_three_five_seven_dvd_mod_11025 sha256=f9465ced653e4a4ecce592108ee98792f59703423feae65f1e463de2f0a3e7ad
-- simp.AI include begin: giuga_branch_prime_dvd_forces_mod_sq sha256=662ee9b5ce2eb0ab18c9c520d65800a4066a6d642687be7868ae7013976fd544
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
-- simp.AI include end: giuga_branch_prime_dvd_forces_mod_sq

-- simp.AI include begin: giuga_branch_three_five_dvd_mod_225 sha256=285c80390a25d2b48a4b31478a99d5bc82fd88e28d641dc6bfec1758d3e6f11e
-- simp.AI include begin: giuga_branch_three_dvd_M_mod_nine sha256=69d54917e7865858b274d3e68f63b411c8f0c01cd4cd6baaf70a0e8ee901e30f
-- simp.AI include begin: dvd_div_add_four_of_deriv_eq_two_mul_sub_four sha256=185f53dfa856e36891b512ad466b9732eb00a9e9f0d6178feb9a6fdc0146d5b4
-- assembly: include the congruence lemma first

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

theorem giuga_branch_three_dvd_M_mod_nine (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) (h3 : (3 : ℕ) ∈ M.primeFactors) : M % 9 = 6 := by
  have hdvd : (3 : ℕ) ∣ M := Nat.dvd_of_mem_primeFactors h3
  have hcong : (3 : ℕ) ∣ M / 3 + 4 := dvd_div_add_four_of_deriv_eq_two_mul_sub_four M 3 hsq h3 hM h
  obtain ⟨k, hk⟩ := hcong
  have hdiv : M = 3 * (M / 3) := by
    have := Nat.div_mul_cancel hdvd
    omega
  omega
-- simp.AI include end: giuga_branch_three_dvd_M_mod_nine

-- simp.AI include begin: giuga_branch_five_dvd_forces_mod_twentyfive sha256=b15f1cc6bfe2c062ca98d96d417759de1a9380d4718fadf5dfbf749b3c12c274
theorem giuga_branch_five_dvd_forces_mod_twentyfive (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) (h5 : 5 ∈ M.primeFactors) :
    M % 25 = 5 := by
  have hdvd5 : 5 ∣ M := Nat.dvd_of_mem_primeFactors h5
  have hco : 5 ∣ M / 5 + 4 := giuga_prime_dvd_cofactor_add_four M hsq hM hderiv 5 h5
  have hnsq : ¬ (5 ^ 2 ∣ M) := not_sq_dvd_of_squarefree M 5 hsq (by norm_num)
  have hM5 : 5 * (M / 5) = M := Nat.mul_div_cancel' hdvd5
  have hndvd : ¬ (5 ∣ M / 5) := by
    intro h
    apply hnsq
    rcases h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← hM5, hk]
    ring
  have hdivmod := Nat.div_add_mod (M / 5) 5
  have hlt : (M / 5) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hne : (M / 5) % 5 ≠ 0 := by
    intro h0
    exact hndvd (Nat.dvd_of_mod_eq_zero h0)
  rcases hco with ⟨t, ht⟩
  have hmod : (M / 5) % 5 = 1 := by omega
  have hMeq : M = 5 * (M / 5) := hM5.symm
  have hq : M / 5 = 5 * (M / 5 / 5) + 1 := by omega
  omega
-- simp.AI include end: giuga_branch_five_dvd_forces_mod_twentyfive

theorem giuga_branch_three_five_dvd_mod_225 (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors) :
    M % 225 = 105 := by
  have h9 : M % 9 = 6 := giuga_branch_three_dvd_M_mod_nine M hsq hM hderiv h3
  have h25 : M % 25 = 5 := giuga_branch_five_dvd_forces_mod_twentyfive M hM hsq hderiv h5
  have hdm := Nat.div_add_mod M 25
  rw [h25] at hdm
  have hdm9 := Nat.div_add_mod (M / 25) 9
  have h1 : M = 25 * (M / 25) + 5 := by omega
  have h2 : (M / 25) % 9 = 4 := by
    have : M % 9 = (25 * (M / 25) + 5) % 9 := by rw [← h1]
    rw [this] at h9
    omega
  have h3' := Nat.div_add_mod (M / 25) 9
  have h4 : M = 225 * ((M / 25) / 9) + 105 := by omega
  rw [h4]
  simp [Nat.add_mod, Nat.mul_mod]
-- simp.AI include end: giuga_branch_three_five_dvd_mod_225

-- simp.AI include begin: crt_mod_225_49 sha256=f222a32a1ac7b7c64173a5825b29fc2faeb5ee24b20f23cc92ed1974f8caa03c
theorem crt_mod_225_49 (M : ℕ) (h225 : M % 225 = 105) (h49 : M % 49 = 21) : M % 11025 = 3255 := by
  omega
-- simp.AI include end: crt_mod_225_49

theorem giuga_branch_three_five_seven_dvd_mod_11025 (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) :
    M % 11025 = 3255 := by
  have h225 : M % 225 = 105 :=
    giuga_branch_three_five_dvd_mod_225 M hsq hM hderiv h3 h5
  have h49' : M % 49 = 7 * (7 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 7 hM hsq hderiv h7 (by norm_num)
  have h49 : M % 49 = 21 := by omega
  exact crt_mod_225_49 M h225 h49
-- simp.AI include end: giuga_branch_three_five_seven_dvd_mod_11025

-- simp.AI include begin: crt_mod_11025_121 sha256=fffafdba1267923a5a72c6e523bbec97fbc4a9e40f8d4112c0f81bf92f333b0f
theorem crt_mod_11025_121 (M : ℕ) (h11025 : M % 11025 = 3255) (h121 : M % 121 = 77) : M % 1334025 = 168630 := by
  omega
-- simp.AI include end: crt_mod_11025_121
theorem giuga_branch_three_five_seven_eleven_dvd_mod (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors) :
    M % 1334025 = 168630 := by
  have h11025 : M % 11025 = 3255 :=
    giuga_branch_three_five_seven_dvd_mod_11025 M hsq hM hderiv h3 h5 h7
  have h121 : M % 121 = 77 := by
    have h := giuga_branch_prime_dvd_forces_mod_sq M 11 hM hsq hderiv h11 (by norm_num)
    norm_num at h
    exact h
  exact crt_mod_11025_121 M h11025 h121
