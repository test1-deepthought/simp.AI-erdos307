-- giuga_branch_hundredeightyone_stratum

-- simp.AI include begin: giuga_stratum_step sha256=164368fccea88dc7f8b8aaf3882011fab00d8aaf23625c353930f6d8504fccc3
theorem giuga_stratum_step (M r L q r' : ℕ)
    (hMres : M % L = r) (hqsq : M % (q * q) = q * (q - 4))
    (hr1 : r' % L = r) (hr2 : r' % (q * q) = q * (q - 4))
    (hcop : Nat.Coprime L (q * q)) (hlt : r' < L * (q * q)) :
    M % (L * (q * q)) = r' := by
  have hm1 : M ≡ r' [MOD L] := by rw [Nat.ModEq, hMres, hr1]
  have hm2 : M ≡ r' [MOD (q * q)] := by rw [Nat.ModEq, hqsq, hr2]
  have hcomb : M % (L * (q * q)) = r' % (L * (q * q)) :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_stratum_step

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

-- simp.AI include begin: giuga_branch_hundredseventynine_stratum sha256=f3d154898449e62a03f2efa57170080e86601613673b18a6481e6d0783b16b9e
-- giuga_branch_hundredseventynine_stratum

-- simp.AI include begin: giuga_stratum_step sha256=164368fccea88dc7f8b8aaf3882011fab00d8aaf23625c353930f6d8504fccc3
theorem crt_modEq_mul_of_coprime (M M1 m n : ℕ) (hmn : Nat.Coprime m n)
    (h1 : M % m = M1 % m) (h2 : M % n = M1 % n) :
    M % (m * n) = M1 % (m * n) := by
  exact (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp ⟨h1, h2⟩
-- simp.AI include end: crt_modEq_mul_of_coprime

-- simp.AI include begin: giuga_branch_prime_dvd_forces_mod_sq sha256=662ee9b5ce2eb0ab18c9c520d65800a4066a6d642687be7868ae7013976fd544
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
-- simp.AI include end: giuga_branch_three_five_seven_eleven_dvd_mod

-- simp.AI include begin: giuga_branch_three_five_seven_eleven_odd_mod sha256=adba6b353169ece6f59ebfdadd0f761e2865074fd51273b87778f79010d8c6ae
theorem giuga_branch_three_five_seven_eleven_odd_mod (M : ℕ) (hmod : M % 1334025 = 168630)
    (hodd : Odd M) : M % 2668050 = 1502655 := by
  have hM2 : M % 2 = 1 := Nat.odd_iff.mp hodd
  have hpair : Nat.ModEq 1334025 M 1502655 ∧ Nat.ModEq 2 M 1502655 := ⟨hmod, hM2⟩
  have hcop : Nat.Coprime 1334025 2 := by norm_num
  have hfin : Nat.ModEq (1334025 * 2) M 1502655 :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp hpair
  exact hfin
-- simp.AI include end: giuga_branch_three_five_seven_eleven_odd_mod

theorem giuga_branch_three_five_seven_eleven_thirteen_dvd_mod
    (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) :
    M % 450900450 = 166921755 := by
  have h133 := giuga_branch_three_five_seven_eleven_dvd_mod M hsq hM hderiv h3 h5 h7 h11
  have hoddmod : M % 2668050 = 1502655 :=
    giuga_branch_three_five_seven_eleven_odd_mod M h133 hodd
  have h13sq := giuga_branch_prime_dvd_forces_mod_sq M 13 hM hsq hderiv h13 (by norm_num)
  have h169 : M % 169 = 117 := by
    simpa using h13sq
  have hc : Nat.Coprime 2668050 169 := by decide
  have e1 : (166921755 : ℕ) % 2668050 = 1502655 := by norm_num
  have e2 : (166921755 : ℕ) % 169 = 117 := by norm_num
  have h1 : M % 2668050 = 166921755 % 2668050 := by rw [hoddmod, e1]
  have h2 : M % 169 = 166921755 % 169 := by rw [h169, e2]
  have hm := crt_modEq_mul_of_coprime M 166921755 2668050 169 hc h1 h2
  have hnum : 2668050 * 169 = 450900450 := by norm_num
  rw [hm, hnum]
-- simp.AI include end: giuga_branch_three_five_seven_eleven_thirteen_dvd_mod

theorem giuga_branch_seventeen_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors) :
    M % 130310230050 = 52922274405 := by
  have hA : M % 450900450 = 166921755 :=
    giuga_branch_three_five_seven_eleven_thirteen_dvd_mod M hsq hM hodd hderiv h3 h5 h7 h11 h13
  have hB2 : M % 289 = 221 := by
    have h := giuga_branch_prime_dvd_forces_mod_sq M 17 hM hsq hderiv h17 (by norm_num)
    norm_num at h
    exact h
  have hcop : Nat.Coprime 450900450 289 := by decide
  have e1 : (52922274405 : ℕ) % 450900450 = 166921755 := by norm_num
  have e2 : (52922274405 : ℕ) % 289 = 221 := by norm_num
  have h1 : M % 450900450 = 52922274405 % 450900450 := by rw [hA, e1]
  have h2 : M % 289 = 52922274405 % 289 := by rw [hB2, e2]
  have hc := crt_modEq_mul_of_coprime M 52922274405 450900450 289 hcop h1 h2
  have hmul : (450900450 : ℕ) * 289 = 130310230050 := by norm_num
  have e3 : (52922274405 : ℕ) % 130310230050 = 52922274405 := by norm_num
  rw [hmul] at hc
  rw [e3] at hc
  exact hc
-- simp.AI include end: giuga_branch_seventeen_stratum

theorem giuga_branch_nineteen_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) :
    M % 47041993048050 = 17775113561205 := by
  have h17res : M % 130310230050 = 52922274405 :=
    giuga_branch_seventeen_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17
  have h19sq : M % (19 * 19) = 19 * (19 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 19 hM hsq hderiv h19 (by norm_num)
  have h19res : M % 361 = 285 := by
    norm_num at h19sq
    exact h19sq
  have hx1 : (17775113561205 : ℕ) % 130310230050 = 52922274405 := by norm_num
  have hx2 : (17775113561205 : ℕ) % 361 = 285 := by norm_num
  have hcop : Nat.Coprime 130310230050 361 := by norm_num
  have hm1 : M ≡ 17775113561205 [MOD 130310230050] := by
    rw [Nat.ModEq, h17res, hx1]
  have hm2 : M ≡ 17775113561205 [MOD 361] := by
    rw [Nat.ModEq, h19res, hx2]
  have hcomb : M % (130310230050 * 361) = 17775113561205 % (130310230050 * 361) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 17775113561205 < 130310230050 * 361 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_nineteen_stratum

theorem giuga_branch_twentythree_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors) :
    M % 24885214322418450 = 6603654140288205 := by
  have h19res : M % 47041993048050 = 17775113561205 :=
    giuga_branch_nineteen_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19
  have h23sq : M % (23 * 23) = 23 * (23 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 23 hM hsq hderiv h23 (by norm_num)
  have h23res : M % 529 = 437 := by
    norm_num at h23sq
    exact h23sq
  have hx1 : (6603654140288205 : ℕ) % 47041993048050 = 17775113561205 := by norm_num
  have hx2 : (6603654140288205 : ℕ) % 529 = 437 := by norm_num
  have hcop : Nat.Coprime 47041993048050 529 := by norm_num
  have hm1 : M ≡ 6603654140288205 [MOD 47041993048050] := by
    rw [Nat.ModEq, h19res, hx1]
  have hm2 : M ≡ 6603654140288205 [MOD 529] := by
    rw [Nat.ModEq, h23res, hx2]
  have hcomb : M % (47041993048050 * 529) = 6603654140288205 % (47041993048050 * 529) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 6603654140288205 < 47041993048050 * 529 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_twentythree_stratum

theorem giuga_branch_twentynine_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) :
    M % 20928465245153916450 = 6551415020936340555 := by
  have h23res : M % 24885214322418450 = 6603654140288205 :=
    giuga_branch_twentythree_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
  have h29sq : M % (29 * 29) = 29 * (29 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 29 hM hsq hderiv h29 (by norm_num)
  have h29res : M % 841 = 725 := by
    norm_num at h29sq
    exact h29sq
  have hx1 : (6551415020936340555 : ℕ) % 24885214322418450 = 6603654140288205 := by norm_num
  have hx2 : (6551415020936340555 : ℕ) % 841 = 725 := by norm_num
  have hcop : Nat.Coprime 24885214322418450 841 := by norm_num
  have hm1 : M ≡ 6551415020936340555 [MOD 24885214322418450] := by
    rw [Nat.ModEq, h23res, hx1]
  have hm2 : M ≡ 6551415020936340555 [MOD 841] := by
    rw [Nat.ModEq, h29res, hx2]
  have hcomb : M % (24885214322418450 * 841) = 6551415020936340555 % (24885214322418450 * 841) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 6551415020936340555 < 24885214322418450 * 841 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_twentynine_stratum

theorem giuga_branch_thirtyone_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors) :
    M % 20112255100592913708450 = 4987526143367568455655 := by
  have h29res : M % 20928465245153916450 = 6551415020936340555 :=
    giuga_branch_twentynine_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23 h29
  have h31sq : M % (31 * 31) = 31 * (31 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 31 hM hsq hderiv h31 (by norm_num)
  have h31res : M % 961 = 837 := by
    norm_num at h31sq
    exact h31sq
  have hx1 : (4987526143367568455655 : ℕ) % 20928465245153916450 = 6551415020936340555 := by norm_num
  have hx2 : (4987526143367568455655 : ℕ) % 961 = 837 := by norm_num
  have hcop : Nat.Coprime 20928465245153916450 961 := by norm_num
  have hm1 : M ≡ 4987526143367568455655 [MOD 20928465245153916450] := by
    rw [Nat.ModEq, h29res, hx1]
  have hm2 : M ≡ 4987526143367568455655 [MOD 961] := by
    rw [Nat.ModEq, h31res, hx2]
  have hcomb : M % (20928465245153916450 * 961) = 4987526143367568455655 % (20928465245153916450 * 961) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 4987526143367568455655 < 20928465245153916450 * 961 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_thirtyone_stratum

theorem giuga_branch_thirtyseven_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) :
    M % 27533677232711698866868050 = 2961489025930525883597805 := by
  have h31res : M % 20112255100592913708450 = 4987526143367568455655 :=
    giuga_branch_thirtyone_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23 h29 h31
  have h37sq : M % (37 * 37) = 37 * (37 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 37 hM hsq hderiv h37 (by norm_num)
  have h37res : M % 1369 = 1221 := by
    norm_num at h37sq
    exact h37sq
  have hx1 : (2961489025930525883597805 : ℕ) % 20112255100592913708450 = 4987526143367568455655 := by norm_num
  have hx2 : (2961489025930525883597805 : ℕ) % 1369 = 1221 := by norm_num
  have hcop : Nat.Coprime 20112255100592913708450 1369 := by norm_num
  have hm1 : M ≡ 2961489025930525883597805 [MOD 20112255100592913708450] := by
    rw [Nat.ModEq, h31res, hx1]
  have hm2 : M ≡ 2961489025930525883597805 [MOD 1369] := by
    rw [Nat.ModEq, h37res, hx2]
  have hcomb : M % (20112255100592913708450 * 1369) = 2961489025930525883597805 % (20112255100592913708450 * 1369) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 2961489025930525883597805 < 20112255100592913708450 * 1369 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_thirtyseven_stratum

theorem giuga_branch_fortyone_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors) :
    M % 46284111428188365795205192050 = 32823104750418275575190313405 := by
  have h37res : M % 27533677232711698866868050 = 2961489025930525883597805 :=
    giuga_branch_thirtyseven_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37
  have h41sq : M % (41 * 41) = 41 * (41 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 41 hM hsq hderiv h41 (by norm_num)
  have h41res : M % 1681 = 1517 := by
    norm_num at h41sq
    exact h41sq
  have hx1 : (32823104750418275575190313405 : ℕ) % 27533677232711698866868050 = 2961489025930525883597805 := by norm_num
  have hx2 : (32823104750418275575190313405 : ℕ) % 1681 = 1517 := by norm_num
  have hcop : Nat.Coprime 27533677232711698866868050 1681 := by norm_num
  have hm1 : M ≡ 32823104750418275575190313405 [MOD 27533677232711698866868050] := by
    rw [Nat.ModEq, h37res, hx1]
  have hm2 : M ≡ 32823104750418275575190313405 [MOD 1681] := by
    rw [Nat.ModEq, h41res, hx2]
  have hcomb : M % (27533677232711698866868050 * 1681) = 32823104750418275575190313405 % (27533677232711698866868050 * 1681) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 32823104750418275575190313405 < 27533677232711698866868050 * 1681 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_fortyone_stratum

theorem giuga_branch_fortythree_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) :
    M % 85579322030720288355334400100450 = 13964340644635116379931953120455 := by
  have h41res : M % 46284111428188365795205192050 = 32823104750418275575190313405 :=
    giuga_branch_fortyone_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41
  have h43sq : M % (43 * 43) = 43 * (43 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 43 hM hsq hderiv h43 (by norm_num)
  have h43res : M % 1849 = 1677 := by
    norm_num at h43sq
    exact h43sq
  have hx1 : (13964340644635116379931953120455 : ℕ) % 46284111428188365795205192050 = 32823104750418275575190313405 := by norm_num
  have hx2 : (13964340644635116379931953120455 : ℕ) % 1849 = 1677 := by norm_num
  have hcop : Nat.Coprime 46284111428188365795205192050 1849 := by norm_num
  have hm1 : M ≡ 13964340644635116379931953120455 [MOD 46284111428188365795205192050] := by
    rw [Nat.ModEq, h41res, hx1]
  have hm2 : M ≡ 13964340644635116379931953120455 [MOD 1849] := by
    rw [Nat.ModEq, h43res, hx2]
  have hcomb : M % (46284111428188365795205192050 * 1849) = 13964340644635116379931953120455 % (46284111428188365795205192050 * 1849) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 13964340644635116379931953120455 < 46284111428188365795205192050 * 1849 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_fortythree_stratum

theorem giuga_branch_fortyseven_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors) :
    M % 189044722365861116976933689821894050 = 110154551794181646229695304882399605 := by
  have h43res : M % 85579322030720288355334400100450 = 13964340644635116379931953120455 :=
    giuga_branch_fortythree_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43
  have h47sq : M % (47 * 47) = 47 * (47 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 47 hM hsq hderiv h47 (by norm_num)
  have h47res : M % 2209 = 2021 := by
    norm_num at h47sq
    exact h47sq
  have hx1 : (110154551794181646229695304882399605 : ℕ) % 85579322030720288355334400100450 = 13964340644635116379931953120455 := by norm_num
  have hx2 : (110154551794181646229695304882399605 : ℕ) % 2209 = 2021 := by norm_num
  have hcop : Nat.Coprime 85579322030720288355334400100450 2209 := by norm_num
  have hm1 : M ≡ 110154551794181646229695304882399605 [MOD 85579322030720288355334400100450] := by
    rw [Nat.ModEq, h43res, hx1]
  have hm2 : M ≡ 110154551794181646229695304882399605 [MOD 2209] := by
    rw [Nat.ModEq, h47res, hx2]
  have hcomb : M % (85579322030720288355334400100450 * 2209) = 110154551794181646229695304882399605 % (85579322030720288355334400100450 * 2209) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 110154551794181646229695304882399605 < 85579322030720288355334400100450 * 2209 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_fortyseven_stratum
theorem giuga_branch_fiftythree_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) :
    M % 531026625125703877588206734709700386450 = 521495498836839142268612811833666189505 := by
  have h47res : M % 189044722365861116976933689821894050 = 110154551794181646229695304882399605 :=
    giuga_branch_fortyseven_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47
  have h53sq : M % (53 * 53) = 53 * (53 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 53 hM hsq hderiv h53 (by norm_num)
  have h53res : M % 2809 = 2597 := by
    norm_num at h53sq
    exact h53sq
  have hx1 : (521495498836839142268612811833666189505 : ℕ) % 189044722365861116976933689821894050 = 110154551794181646229695304882399605 := by norm_num
  have hx2 : (521495498836839142268612811833666189505 : ℕ) % 2809 = 2597 := by norm_num
  have hcop : Nat.Coprime 189044722365861116976933689821894050 2809 := by norm_num
  have hm1 : M ≡ 521495498836839142268612811833666189505 [MOD 189044722365861116976933689821894050] := by
    rw [Nat.ModEq, h47res, hx1]
  have hm2 : M ≡ 521495498836839142268612811833666189505 [MOD 2809] := by
    rw [Nat.ModEq, h53res, hx2]
  have hcomb : M % (189044722365861116976933689821894050 * 2809) = 521495498836839142268612811833666189505 % (189044722365861116976933689821894050 * 2809) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 521495498836839142268612811833666189505 < 189044722365861116976933689821894050 * 2809 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_fiftythree_stratum
theorem giuga_branch_fiftynine_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors) :
    M % 1848503682062575197884547643524467045232450 = 1208076041034687456777850727541692344976805 := by
  have h53res : M % 531026625125703877588206734709700386450 = 521495498836839142268612811833666189505 :=
    giuga_branch_fiftythree_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 h53
  have h59sq : M % (59 * 59) = 59 * (59 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 59 hM hsq hderiv h59 (by norm_num)
  have h59res : M % 3481 = 3245 := by
    norm_num at h59sq
    exact h59sq
  have hx1 : (1208076041034687456777850727541692344976805 : ℕ) % 531026625125703877588206734709700386450 = 521495498836839142268612811833666189505 := by norm_num
  have hx2 : (1208076041034687456777850727541692344976805 : ℕ) % 3481 = 3245 := by norm_num
  have hcop : Nat.Coprime 531026625125703877588206734709700386450 3481 := by norm_num
  have hm1 : M ≡ 1208076041034687456777850727541692344976805 [MOD 531026625125703877588206734709700386450] := by
    rw [Nat.ModEq, h53res, hx1]
  have hm2 : M ≡ 1208076041034687456777850727541692344976805 [MOD 3481] := by
    rw [Nat.ModEq, h59res, hx2]
  have hcomb : M % (531026625125703877588206734709700386450 * 3481) = 1208076041034687456777850727541692344976805 % (531026625125703877588206734709700386450 * 3481) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 1208076041034687456777850727541692344976805 < 531026625125703877588206734709700386450 * 3481 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_fiftynine_stratum
theorem giuga_branch_sixtyone_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) :
    M % 6878282200954842311328401781554541875309946450 = 2681538415031768724389371933838018907932029305 := by
  have h59res : M % 1848503682062575197884547643524467045232450 = 1208076041034687456777850727541692344976805 :=
    giuga_branch_fiftynine_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 h53 h59
  have h61sq : M % (61 * 61) = 61 * (61 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 61 hM hsq hderiv h61 (by norm_num)
  have h61res : M % 3721 = 3477 := by
    norm_num at h61sq
    exact h61sq
  have hx1 : (2681538415031768724389371933838018907932029305 : ℕ) % 1848503682062575197884547643524467045232450 = 1208076041034687456777850727541692344976805 := by norm_num
  have hx2 : (2681538415031768724389371933838018907932029305 : ℕ) % 3721 = 3477 := by norm_num
  have hcop : Nat.Coprime 1848503682062575197884547643524467045232450 3721 := by norm_num
  have hm1 : M ≡ 2681538415031768724389371933838018907932029305 [MOD 1848503682062575197884547643524467045232450] := by
    rw [Nat.ModEq, h59res, hx1]
  have hm2 : M ≡ 2681538415031768724389371933838018907932029305 [MOD 3721] := by
    rw [Nat.ModEq, h61res, hx2]
  have hcomb : M % (1848503682062575197884547643524467045232450 * 3721) = 2681538415031768724389371933838018907932029305 % (1848503682062575197884547643524467045232450 * 3721) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 2681538415031768724389371933838018907932029305 < 1848503682062575197884547643524467045232450 * 3721 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_sixtyone_stratum
theorem giuga_branch_sixtyseven_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors) :
    M % 30876608800086287135553195597398338478266349614050 = 24620053535632412400968739348117543390642230373855 := by
  have h61res : M % 6878282200954842311328401781554541875309946450 = 2681538415031768724389371933838018907932029305 :=
    giuga_branch_sixtyone_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 h53 h59 h61
  have h67sq : M % (67 * 67) = 67 * (67 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 67 hM hsq hderiv h67 (by norm_num)
  have h67res : M % 4489 = 4221 := by
    norm_num at h67sq
    exact h67sq
  have hx1 : (24620053535632412400968739348117543390642230373855 : ℕ) % 6878282200954842311328401781554541875309946450 = 2681538415031768724389371933838018907932029305 := by norm_num
  have hx2 : (24620053535632412400968739348117543390642230373855 : ℕ) % 4489 = 4221 := by norm_num
  have hcop : Nat.Coprime 6878282200954842311328401781554541875309946450 4489 := by norm_num
  have hm1 : M ≡ 24620053535632412400968739348117543390642230373855 [MOD 6878282200954842311328401781554541875309946450] := by
    rw [Nat.ModEq, h61res, hx1]
  have hm2 : M ≡ 24620053535632412400968739348117543390642230373855 [MOD 4489] := by
    rw [Nat.ModEq, h67res, hx2]
  have hcomb : M % (6878282200954842311328401781554541875309946450 * 4489) = 24620053535632412400968739348117543390642230373855 % (6878282200954842311328401781554541875309946450 * 4489) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 24620053535632412400968739348117543390642230373855 < 6878282200954842311328401781554541875309946450 * 4489 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_sixtyseven_stratum
theorem giuga_branch_seventyone_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) :
    M % 155648984961234973450323659006485024268940668404426050 = 84533898339371800302410065089427369958405641124028705 := by
  have h67res : M % 30876608800086287135553195597398338478266349614050 = 24620053535632412400968739348117543390642230373855 :=
    giuga_branch_sixtyseven_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 h53 h59 h61 h67
  have h71sq : M % (71 * 71) = 71 * (71 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 71 hM hsq hderiv h71 (by norm_num)
  have h71res : M % 5041 = 4757 := by
    norm_num at h71sq
    exact h71sq
  have hx1 : (84533898339371800302410065089427369958405641124028705 : ℕ) % 30876608800086287135553195597398338478266349614050 = 24620053535632412400968739348117543390642230373855 := by norm_num
  have hx2 : (84533898339371800302410065089427369958405641124028705 : ℕ) % 5041 = 4757 := by norm_num
  have hcop : Nat.Coprime 30876608800086287135553195597398338478266349614050 5041 := by norm_num
  have hm1 : M ≡ 84533898339371800302410065089427369958405641124028705 [MOD 30876608800086287135553195597398338478266349614050] := by
    rw [Nat.ModEq, h67res, hx1]
  have hm2 : M ≡ 84533898339371800302410065089427369958405641124028705 [MOD 5041] := by
    rw [Nat.ModEq, h71res, hx2]
  have hcomb : M % (30876608800086287135553195597398338478266349614050 * 5041) = 84533898339371800302410065089427369958405641124028705 % (30876608800086287135553195597398338478266349614050 * 5041) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 84533898339371800302410065089427369958405641124028705 < 30876608800086287135553195597398338478266349614050 * 5041 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_seventyone_stratum
theorem giuga_branch_seventythree_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors) :
    M % 829453440858421173516774778845558694329184821927186420450 = 496293497954756467159934234977763684739341256514434276105 := by
  have h71res : M % 155648984961234973450323659006485024268940668404426050 = 84533898339371800302410065089427369958405641124028705 :=
    giuga_branch_seventyone_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71
  have h73sq : M % (73 * 73) = 73 * (73 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 73 hM hsq hderiv h73 (by norm_num)
  have h73res : M % 5329 = 5037 := by
    norm_num at h73sq
    exact h73sq
  have hx1 : (496293497954756467159934234977763684739341256514434276105 : ℕ) % 155648984961234973450323659006485024268940668404426050 = 84533898339371800302410065089427369958405641124028705 := by norm_num
  have hx2 : (496293497954756467159934234977763684739341256514434276105 : ℕ) % 5329 = 5037 := by norm_num
  have hcop : Nat.Coprime 155648984961234973450323659006485024268940668404426050 5329 := by norm_num
  have hm1 : M ≡ 496293497954756467159934234977763684739341256514434276105 [MOD 155648984961234973450323659006485024268940668404426050] := by
    rw [Nat.ModEq, h71res, hx1]
  have hm2 : M ≡ 496293497954756467159934234977763684739341256514434276105 [MOD 5329] := by
    rw [Nat.ModEq, h73res, hx2]
  have hcomb : M % (155648984961234973450323659006485024268940668404426050 * 5329) = 496293497954756467159934234977763684739341256514434276105 % (155648984961234973450323659006485024268940668404426050 * 5329) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 496293497954756467159934234977763684739341256514434276105 < 155648984961234973450323659006485024268940668404426050 * 5329 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_seventythree_stratum
theorem giuga_branch_seventynine_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) :
    M % 5176618924397406543918191394775131811308442473647570450028450 = 1386512993172376537413690589685906341908807178696842942848055 := by
  have h73res : M % 829453440858421173516774778845558694329184821927186420450 = 496293497954756467159934234977763684739341256514434276105 :=
    giuga_branch_seventythree_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73
  have h79sq : M % (79 * 79) = 79 * (79 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 79 hM hsq hderiv h79 (by norm_num)
  have h79res : M % 6241 = 5925 := by
    norm_num at h79sq
    exact h79sq
  have hx1 : (1386512993172376537413690589685906341908807178696842942848055 : ℕ) % 829453440858421173516774778845558694329184821927186420450 = 496293497954756467159934234977763684739341256514434276105 := by norm_num
  have hx2 : (1386512993172376537413690589685906341908807178696842942848055 : ℕ) % 6241 = 5925 := by norm_num
  have hcop : Nat.Coprime 829453440858421173516774778845558694329184821927186420450 6241 := by norm_num
  have hm1 : M ≡ 1386512993172376537413690589685906341908807178696842942848055 [MOD 829453440858421173516774778845558694329184821927186420450] := by
    rw [Nat.ModEq, h73res, hx1]
  have hm2 : M ≡ 1386512993172376537413690589685906341908807178696842942848055 [MOD 6241] := by
    rw [Nat.ModEq, h79res, hx2]
  have hcomb : M % (829453440858421173516774778845558694329184821927186420450 * 6241) = 1386512993172376537413690589685906341908807178696842942848055 % (829453440858421173516774778845558694329184821927186420450 * 6241) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 1386512993172376537413690589685906341908807178696842942848055 < 829453440858421173516774778845558694329184821927186420450 * 6241 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_seventynine_stratum

theorem giuga_branch_eightythree_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors) :
    M % 35661727770173733681052420518605883048103860200958112830245992050 = 11245002816784339389927725400041272200503845859941219860404641455 := by
  have h79res : M % 5176618924397406543918191394775131811308442473647570450028450 = 1386512993172376537413690589685906341908807178696842942848055 :=
    giuga_branch_seventynine_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79
  have h83sq : M % (83 * 83) = 83 * (83 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 83 hM hsq hderiv h83 (by norm_num)
  have h83res : M % 6889 = 6557 := by
    norm_num at h83sq
    exact h83sq
  have hx1 : (11245002816784339389927725400041272200503845859941219860404641455 : ℕ) % 5176618924397406543918191394775131811308442473647570450028450 = 1386512993172376537413690589685906341908807178696842942848055 := by norm_num
  have hx2 : (11245002816784339389927725400041272200503845859941219860404641455 : ℕ) % 6889 = 6557 := by norm_num
  have hcop : Nat.Coprime 5176618924397406543918191394775131811308442473647570450028450 6889 := by norm_num
  have hm1 : M ≡ 11245002816784339389927725400041272200503845859941219860404641455 [MOD 5176618924397406543918191394775131811308442473647570450028450] := by
    rw [Nat.ModEq, h79res, hx1]
  have hm2 : M ≡ 11245002816784339389927725400041272200503845859941219860404641455 [MOD 6889] := by
    rw [Nat.ModEq, h83res, hx2]
  have hcomb : M % (5176618924397406543918191394775131811308442473647570450028450 * 6889) = 11245002816784339389927725400041272200503845859941219860404641455 % (5176618924397406543918191394775131811308442473647570450028450 * 6889) :=
    Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp ⟨hm1, hm2⟩
  have hlt : 11245002816784339389927725400041272200503845859941219860404641455 < 5176618924397406543918191394775131811308442473647570450028450 * 6889 := by norm_num
  rw [Nat.mod_eq_of_lt hlt] at hcomb
  have hL : 5176618924397406543918191394775131811308442473647570450028450 * 6889 = 35661727770173733681052420518605883048103860200958112830245992050 := by norm_num
  rw [hL] at hcomb
  exact hcomb
-- simp.AI include end: giuga_branch_eightythree_stratum

-- simp.AI include begin: giuga_stratum_step sha256=164368fccea88dc7f8b8aaf3882011fab00d8aaf23625c353930f6d8504fccc3
theorem giuga_branch_eightyine_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) :
    M % 282476545667546144487616222927877199624030676651789211728378503028050 =
      241369818551352613892752709795324657741767429685944448854965278835855 := by
  have h83res : M % 35661727770173733681052420518605883048103860200958112830245992050 =
      11245002816784339389927725400041272200503845859941219860404641455 :=
    giuga_branch_eightythree_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83
  have h89sq : M % (89 * 89) = 89 * (89 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 89 hM hsq hderiv h89 (by norm_num)
  have hr1 : (241369818551352613892752709795324657741767429685944448854965278835855 : ℕ) %
      35661727770173733681052420518605883048103860200958112830245992050 =
      11245002816784339389927725400041272200503845859941219860404641455 := by norm_num
  have hr2 : (241369818551352613892752709795324657741767429685944448854965278835855 : ℕ) %
      (89 * 89) = 89 * (89 - 4) := by norm_num
  have hcop : Nat.Coprime 35661727770173733681052420518605883048103860200958112830245992050
      (89 * 89) := by norm_num
  have hlt : (241369818551352613892752709795324657741767429685944448854965278835855 : ℕ) <
      35661727770173733681052420518605883048103860200958112830245992050 * (89 * 89) := by norm_num
  have hstep := giuga_stratum_step M
    (11245002816784339389927725400041272200503845859941219860404641455)
    (35661727770173733681052420518605883048103860200958112830245992050) 89
    (241369818551352613892752709795324657741767429685944448854965278835855)
    h83res h89sq hr1 hr2 hcop hlt
  have hL : 35661727770173733681052420518605883048103860200958112830245992050 * (89 * 89) =
      282476545667546144487616222927877199624030676651789211728378503028050 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_eightyine_stratum

theorem giuga_branch_ninetyseven_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors) :
    M % 2657821818185941673483981041528396571262504636616684693152313334990922450 =
      2651283750908471918630171004887922843129269667806727696519687216197085105 := by
  have h89res : M % 282476545667546144487616222927877199624030676651789211728378503028050 =
      241369818551352613892752709795324657741767429685944448854965278835855 :=
    giuga_branch_eightyine_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89
  have h97sq : M % (97 * 97) = 97 * (97 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 97 hM hsq hderiv h97 (by norm_num)
  have hr1 : (2651283750908471918630171004887922843129269667806727696519687216197085105 : ℕ) %
      282476545667546144487616222927877199624030676651789211728378503028050 =
      241369818551352613892752709795324657741767429685944448854965278835855 := by norm_num
  have hr2 : (2651283750908471918630171004887922843129269667806727696519687216197085105 : ℕ) %
      (97 * 97) = 97 * (97 - 4) := by norm_num
  have hcop : Nat.Coprime 282476545667546144487616222927877199624030676651789211728378503028050
      (97 * 97) := by norm_num
  have hlt : (2651283750908471918630171004887922843129269667806727696519687216197085105 : ℕ) <
      282476545667546144487616222927877199624030676651789211728378503028050 * (97 * 97) := by norm_num
  have hstep := giuga_stratum_step M
    (241369818551352613892752709795324657741767429685944448854965278835855)
    (282476545667546144487616222927877199624030676651789211728378503028050) 97
    (2651283750908471918630171004887922843129269667806727696519687216197085105)
    h89res h97sq hr1 hr2 hcop hlt
  have hL : 282476545667546144487616222927877199624030676651789211728378503028050 * (97 * 97) =
      2657821818185941673483981041528396571262504636616684693152313334990922450 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_ninetyseven_stratum

theorem giuga_branch_hundredone_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) :
    M % 27112440367314791011210090604631173423448809798126800554846748330242399912450 =
      462454458297076381431358891189300529671542571802493179611869894169626668955 := by
  have h97res : M % 2657821818185941673483981041528396571262504636616684693152313334990922450 =
      2651283750908471918630171004887922843129269667806727696519687216197085105 :=
    giuga_branch_ninetyseven_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97
  have h101sq : M % (101 * 101) = 101 * (101 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 101 hM hsq hderiv h101 (by norm_num)
  have hr1 : (462454458297076381431358891189300529671542571802493179611869894169626668955 : ℕ) %
      2657821818185941673483981041528396571262504636616684693152313334990922450 =
      2651283750908471918630171004887922843129269667806727696519687216197085105 := by norm_num
  have hr2 : (462454458297076381431358891189300529671542571802493179611869894169626668955 : ℕ) %
      (101 * 101) = 101 * (101 - 4) := by norm_num
  have hcop : Nat.Coprime 2657821818185941673483981041528396571262504636616684693152313334990922450
      (101 * 101) := by norm_num
  have hlt : (462454458297076381431358891189300529671542571802493179611869894169626668955 : ℕ) <
      2657821818185941673483981041528396571262504636616684693152313334990922450 * (101 * 101) := by norm_num
  have hstep := giuga_stratum_step M
    (2651283750908471918630171004887922843129269667806727696519687216197085105)
    (2657821818185941673483981041528396571262504636616684693152313334990922450) 101
    (462454458297076381431358891189300529671542571802493179611869894169626668955)
    h97res h101sq hr1 hr2 hcop hlt
  have hL : 2657821818185941673483981041528396571262504636616684693152313334990922450 * (101 * 101) =
      27112440367314791011210090604631173423448809798126800554846748330242399912450 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredone_stratum

theorem giuga_branch_hundredthree_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors) :
    M % 287635879856842617837927851224532118849368423148327227086369153035541620671182050 =
      109778733501715885880771088217042810492073902415187217939754095859045646872179005 := by
  have h101res : M %
      27112440367314791011210090604631173423448809798126800554846748330242399912450 =
      462454458297076381431358891189300529671542571802493179611869894169626668955 :=
    giuga_branch_hundredone_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101
  have h103sq : M % (103 * 103) = 103 * (103 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 103 hM hsq hderiv h103 (by norm_num)
  have hr1 : (109778733501715885880771088217042810492073902415187217939754095859045646872179005 : ℕ) %
      27112440367314791011210090604631173423448809798126800554846748330242399912450 =
      462454458297076381431358891189300529671542571802493179611869894169626668955 := by norm_num
  have hr2 : (109778733501715885880771088217042810492073902415187217939754095859045646872179005 : ℕ) %
      (103 * 103) = 103 * (103 - 4) := by norm_num
  have hcop : Nat.Coprime 27112440367314791011210090604631173423448809798126800554846748330242399912450
      (103 * 103) := by norm_num
  have hlt : (109778733501715885880771088217042810492073902415187217939754095859045646872179005 : ℕ) <
      27112440367314791011210090604631173423448809798126800554846748330242399912450 * (103 * 103) := by norm_num
  have hstep := giuga_stratum_step M
    (462454458297076381431358891189300529671542571802493179611869894169626668955)
    (27112440367314791011210090604631173423448809798126800554846748330242399912450) 103
    (109778733501715885880771088217042810492073902415187217939754095859045646872179005)
    h101res h103sq hr1 hr2 hcop hlt
  have hL : 27112440367314791011210090604631173423448809798126800554846748330242399912450 * (103 * 103) =
      287635879856842617837927851224532118849368423148327227086369153035541620671182050 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredthree_stratum

theorem giuga_branch_hundredseven_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) :
    M % 3293143188480991131626435968669668228706419076625198422911840433103916015064363290450 =
      1439152085657285332929033810764551233413882294913496304331044626732673773864795975155 := by
  have h103res : M %
      287635879856842617837927851224532118849368423148327227086369153035541620671182050 =
      109778733501715885880771088217042810492073902415187217939754095859045646872179005 :=
    giuga_branch_hundredthree_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103
  have h107sq : M % (107 * 107) = 107 * (107 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 107 hM hsq hderiv h107 (by norm_num)
  have hr1 : (1439152085657285332929033810764551233413882294913496304331044626732673773864795975155 : ℕ) %
      287635879856842617837927851224532118849368423148327227086369153035541620671182050 =
      109778733501715885880771088217042810492073902415187217939754095859045646872179005 := by norm_num
  have hr2 : (1439152085657285332929033810764551233413882294913496304331044626732673773864795975155 : ℕ) %
      (107 * 107) = 107 * (107 - 4) := by norm_num
  have hcop : Nat.Coprime 287635879856842617837927851224532118849368423148327227086369153035541620671182050
      (107 * 107) := by norm_num
  have hlt : (1439152085657285332929033810764551233413882294913496304331044626732673773864795975155 : ℕ) <
      287635879856842617837927851224532118849368423148327227086369153035541620671182050 * (107 * 107) := by norm_num
  have hstep := giuga_stratum_step M
    (109778733501715885880771088217042810492073902415187217939754095859045646872179005)
    (287635879856842617837927851224532118849368423148327227086369153035541620671182050) 107
    (1439152085657285332929033810764551233413882294913496304331044626732673773864795975155)
    h103res h107sq hr1 hr2 hcop hlt
  have hL : 287635879856842617837927851224532118849368423148327227086369153035541620671182050 * (107 * 107) =
      3293143188480991131626435968669668228706419076625198422911840433103916015064363290450 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredseven_stratum

theorem giuga_branch_hundrednine_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors) :
    M % 39125834222342655634853685743764328225260965049383982462615576185707626174979700253836450 =
      4677702479728664692242468109321693435996528971102695256839144459634293415165260668414155 := by
  have h107res : M %
      3293143188480991131626435968669668228706419076625198422911840433103916015064363290450 =
      1439152085657285332929033810764551233413882294913496304331044626732673773864795975155 :=
    giuga_branch_hundredseven_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107
  have h109sq : M % (109 * 109) = 109 * (109 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 109 hM hsq hderiv h109 (by norm_num)
  have hr1 : (4677702479728664692242468109321693435996528971102695256839144459634293415165260668414155 : ℕ) %
      3293143188480991131626435968669668228706419076625198422911840433103916015064363290450 =
      1439152085657285332929033810764551233413882294913496304331044626732673773864795975155 := by norm_num
  have hr2 : (4677702479728664692242468109321693435996528971102695256839144459634293415165260668414155 : ℕ) %
      (109 * 109) = 109 * (109 - 4) := by norm_num
  have hcop : Nat.Coprime 3293143188480991131626435968669668228706419076625198422911840433103916015064363290450
      (109 * 109) := by norm_num
  have hlt : (4677702479728664692242468109321693435996528971102695256839144459634293415165260668414155 : ℕ) <
      3293143188480991131626435968669668228706419076625198422911840433103916015064363290450 * (109 * 109) := by norm_num
  have hstep := giuga_stratum_step M
    (1439152085657285332929033810764551233413882294913496304331044626732673773864795975155)
    (3293143188480991131626435968669668228706419076625198422911840433103916015064363290450) 109
    (4677702479728664692242468109321693435996528971102695256839144459634293415165260668414155)
    h107res h109sq hr1 hr2 hcop hlt
  have hL : 3293143188480991131626435968669668228706419076625198422911840433103916015064363290450 * (109 * 109) =
      39125834222342655634853685743764328225260965049383982462615576185707626174979700253836450 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundrednine_stratum

theorem giuga_branch_hundredthirteen_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors)
    (h113 : (113 : ℕ) ∈ M.primeFactors) :
    M % 499597777185093369801446713262126707108357262715584072065138292315300678628315792541237630050 =
      56267627314208467467611842567642425681361264269985269476498037699507200733035974225685229255 := by
  have h109res : M %
      39125834222342655634853685743764328225260965049383982462615576185707626174979700253836450 =
      4677702479728664692242468109321693435996528971102695256839144459634293415165260668414155 :=
    giuga_branch_hundrednine_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109
  have h113sq : M % (113 * 113) = 113 * (113 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 113 hM hsq hderiv h113 (by norm_num)
  have hr1 : (56267627314208467467611842567642425681361264269985269476498037699507200733035974225685229255 : ℕ) %
      39125834222342655634853685743764328225260965049383982462615576185707626174979700253836450 =
      4677702479728664692242468109321693435996528971102695256839144459634293415165260668414155 := by norm_num
  have hr2 : (56267627314208467467611842567642425681361264269985269476498037699507200733035974225685229255 : ℕ) %
      (113 * 113) = 113 * (113 - 4) := by norm_num
  have hcop : Nat.Coprime 39125834222342655634853685743764328225260965049383982462615576185707626174979700253836450
      (113 * 113) := by norm_num
  have hlt : (56267627314208467467611842567642425681361264269985269476498037699507200733035974225685229255 : ℕ) <
      39125834222342655634853685743764328225260965049383982462615576185707626174979700253836450 * (113 * 113) := by norm_num
  have hstep := giuga_stratum_step M
    (4677702479728664692242468109321693435996528971102695256839144459634293415165260668414155)
    (39125834222342655634853685743764328225260965049383982462615576185707626174979700253836450) 113
    (56267627314208467467611842567642425681361264269985269476498037699507200733035974225685229255)
    h109res h113sq hr1 hr2 hcop hlt
  have hL : 39125834222342655634853685743764328225260965049383982462615576185707626174979700253836450 * (113 * 113) =
      499597777185093369801446713262126707108357262715584072065138292315300678628315792541237630050 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredthirteen_stratum

theorem giuga_branch_hundredtwentyseven_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors)
    (h113 : (113 : ℕ) ∈ M.primeFactors) (h127 : (127 : ℕ) ∈ M.primeFactors) :
    M % 8058012548218370961527534038204841658950694290339655498338615516753484645596105417897621735076450 =
      7104336659199341927044039874430009417506521637079875490035743014761275157295383605910624784540255 := by
  have h113res : M %
      499597777185093369801446713262126707108357262715584072065138292315300678628315792541237630050 =
      56267627314208467467611842567642425681361264269985269476498037699507200733035974225685229255 :=
    giuga_branch_hundredthirteen_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113
  have h127sq : M % (127 * 127) = 127 * (127 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 127 hM hsq hderiv h127 (by norm_num)
  have hr1 : (7104336659199341927044039874430009417506521637079875490035743014761275157295383605910624784540255 : ℕ) %
      499597777185093369801446713262126707108357262715584072065138292315300678628315792541237630050 =
      56267627314208467467611842567642425681361264269985269476498037699507200733035974225685229255 := by norm_num
  have hr2 : (7104336659199341927044039874430009417506521637079875490035743014761275157295383605910624784540255 : ℕ) %
      (127 * 127) = 127 * (127 - 4) := by norm_num
  have hcop : Nat.Coprime 499597777185093369801446713262126707108357262715584072065138292315300678628315792541237630050
      (127 * 127) := by norm_num
  have hlt : (7104336659199341927044039874430009417506521637079875490035743014761275157295383605910624784540255 : ℕ) <
      499597777185093369801446713262126707108357262715584072065138292315300678628315792541237630050 * (127 * 127) := by norm_num
  have hstep := giuga_stratum_step M
    (56267627314208467467611842567642425681361264269985269476498037699507200733035974225685229255)
    (499597777185093369801446713262126707108357262715584072065138292315300678628315792541237630050) 127
    (7104336659199341927044039874430009417506521637079875490035743014761275157295383605910624784540255)
    h113res h127sq hr1 hr2 hcop hlt
  have hL : 499597777185093369801446713262126707108357262715584072065138292315300678628315792541237630050 * (127 * 127) =
      8058012548218370961527534038204841658950694290339655498338615516753484645596105417897621735076450 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredtwentyseven_stratum

theorem giuga_branch_hundredthirtyone_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors)
    (h113 : (113 : ℕ) ∈ M.primeFactors) (h127 : (127 : ℕ) ∈ M.primeFactors)
    (h131 : (131 : ℕ) ∈ M.primeFactors) :
    M % 138283553339975464070774011629633287709252864716518828006988980883006550003074765076541086595646958450 =
      49265735043918101029744859615420627070583100718483393936833992396928812913686287803214072291306879105 := by
  have h127res : M %
      8058012548218370961527534038204841658950694290339655498338615516753484645596105417897621735076450 =
      7104336659199341927044039874430009417506521637079875490035743014761275157295383605910624784540255 :=
    giuga_branch_hundredtwentyseven_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113 h127
  have h131sq : M % (131 * 131) = 131 * (131 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 131 hM hsq hderiv h131 (by norm_num)
  have hr1 : (49265735043918101029744859615420627070583100718483393936833992396928812913686287803214072291306879105 : ℕ) %
      8058012548218370961527534038204841658950694290339655498338615516753484645596105417897621735076450 =
      7104336659199341927044039874430009417506521637079875490035743014761275157295383605910624784540255 := by norm_num
  have hr2 : (49265735043918101029744859615420627070583100718483393936833992396928812913686287803214072291306879105 : ℕ) %
      (131 * 131) = 131 * (131 - 4) := by norm_num
  have hcop : Nat.Coprime 8058012548218370961527534038204841658950694290339655498338615516753484645596105417897621735076450
      (131 * 131) := by norm_num
  have hlt : (49265735043918101029744859615420627070583100718483393936833992396928812913686287803214072291306879105 : ℕ) <
      8058012548218370961527534038204841658950694290339655498338615516753484645596105417897621735076450 * (131 * 131) := by norm_num
  have hstep := giuga_stratum_step M
    (7104336659199341927044039874430009417506521637079875490035743014761275157295383605910624784540255)
    (8058012548218370961527534038204841658950694290339655498338615516753484645596105417897621735076450) 131
    (49265735043918101029744859615420627070583100718483393936833992396928812913686287803214072291306879105)
    h127res h131sq hr1 hr2 hcop hlt
  have hL : 8058012548218370961527534038204841658950694290339655498338615516753484645596105417897621735076450 * (131 * 131) =
      138283553339975464070774011629633287709252864716518828006988980883006550003074765076541086595646958450 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredthirtyone_stratum

theorem giuga_branch_hundredthirtyseven_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors)
    (h113 : (113 : ℕ) ∈ M.primeFactors) (h127 : (127 : ℕ) ∈ M.primeFactors)
    (h131 : (131 : ℕ) ∈ M.primeFactors) (h137 : (137 : ℕ) ∈ M.primeFactors) :
    M % 2595444012637999485144357424276587177014967017864341882863176182193149937007710265721599654313697763148050 =
      2296385952498676474460302981981305796326923654583230141277995850535603698163973235148844498079604698899805 := by
  have h131res : M %
      138283553339975464070774011629633287709252864716518828006988980883006550003074765076541086595646958450 =
      49265735043918101029744859615420627070583100718483393936833992396928812913686287803214072291306879105 :=
    giuga_branch_hundredthirtyone_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113 h127 h131
  have h137sq : M % (137 * 137) = 137 * (137 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 137 hM hsq hderiv h137 (by norm_num)
  have hr1 : (2296385952498676474460302981981305796326923654583230141277995850535603698163973235148844498079604698899805 : ℕ) %
      138283553339975464070774011629633287709252864716518828006988980883006550003074765076541086595646958450 =
      49265735043918101029744859615420627070583100718483393936833992396928812913686287803214072291306879105 := by norm_num
  have hr2 : (2296385952498676474460302981981305796326923654583230141277995850535603698163973235148844498079604698899805 : ℕ) %
      (137 * 137) = 137 * (137 - 4) := by norm_num
  have hcop : Nat.Coprime 138283553339975464070774011629633287709252864716518828006988980883006550003074765076541086595646958450
      (137 * 137) := by norm_num
  have hlt : (2296385952498676474460302981981305796326923654583230141277995850535603698163973235148844498079604698899805 : ℕ) <
      138283553339975464070774011629633287709252864716518828006988980883006550003074765076541086595646958450 * (137 * 137) := by norm_num
  have hstep := giuga_stratum_step M
    (49265735043918101029744859615420627070583100718483393936833992396928812913686287803214072291306879105)
    (138283553339975464070774011629633287709252864716518828006988980883006550003074765076541086595646958450) 137
    (2296385952498676474460302981981305796326923654583230141277995850535603698163973235148844498079604698899805)
    h131res h137sq hr1 hr2 hcop hlt
  have hL : 138283553339975464070774011629633287709252864716518828006988980883006550003074765076541086595646958450 * (137 * 137) =
      2595444012637999485144357424276587177014967017864341882863176182193149937007710265721599654313697763148050 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredthirtyseven_stratum

theorem giuga_branch_hundredthirtynine_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors)
    (h113 : (113 : ℕ) ∈ M.primeFactors) (h127 : (127 : ℕ) ∈ M.primeFactors)
    (h131 : (131 : ℕ) ∈ M.primeFactors) (h137 : (137 : ℕ) ∈ M.primeFactors)
    (h139 : (139 : ℕ) ∈ M.primeFactors) :
    M % 50146573768178788052474129794447940847106177752156949518799427016153849932925970044007026920994954481783474050 =
      4726004488953657739437190815165369967963566896167685456952258647442068489052196656848460215349009533628350805 := by
  have h137res : M %
      2595444012637999485144357424276587177014967017864341882863176182193149937007710265721599654313697763148050 =
      2296385952498676474460302981981305796326923654583230141277995850535603698163973235148844498079604698899805 :=
    giuga_branch_hundredthirtyseven_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113 h127 h131 h137
  have h139sq : M % (139 * 139) = 139 * (139 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 139 hM hsq hderiv h139 (by norm_num)
  have hr1 : (4726004488953657739437190815165369967963566896167685456952258647442068489052196656848460215349009533628350805 : ℕ) %
      2595444012637999485144357424276587177014967017864341882863176182193149937007710265721599654313697763148050 =
      2296385952498676474460302981981305796326923654583230141277995850535603698163973235148844498079604698899805 := by norm_num
  have hr2 : (4726004488953657739437190815165369967963566896167685456952258647442068489052196656848460215349009533628350805 : ℕ) %
      (139 * 139) = 139 * (139 - 4) := by norm_num
  have hcop : Nat.Coprime 2595444012637999485144357424276587177014967017864341882863176182193149937007710265721599654313697763148050
      (139 * 139) := by norm_num
  have hlt : (4726004488953657739437190815165369967963566896167685456952258647442068489052196656848460215349009533628350805 : ℕ) <
      2595444012637999485144357424276587177014967017864341882863176182193149937007710265721599654313697763148050 * (139 * 139) := by norm_num
  have hstep := giuga_stratum_step M
    (2296385952498676474460302981981305796326923654583230141277995850535603698163973235148844498079604698899805)
    (2595444012637999485144357424276587177014967017864341882863176182193149937007710265721599654313697763148050) 139
    (4726004488953657739437190815165369967963566896167685456952258647442068489052196656848460215349009533628350805)
    h137res h139sq hr1 hr2 hcop hlt
  have hL : 2595444012637999485144357424276587177014967017864341882863176182193149937007710265721599654313697763148050 * (139 * 139) =
      50146573768178788052474129794447940847106177752156949518799427016153849932925970044007026920994954481783474050 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredthirtynine_stratum

theorem giuga_branch_hundredfortynine_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors)
    (h113 : (113 : ℕ) ∈ M.primeFactors) (h127 : (127 : ℕ) ∈ M.primeFactors)
    (h131 : (131 : ℕ) ∈ M.primeFactors) (h137 : (137 : ℕ) ∈ M.primeFactors)
    (h139 : (139 : ℕ) ∈ M.primeFactors) (h149 : (149 : ℕ) ∈ M.primeFactors) :
    M % 1113304084227337273552978155566538734746604252275636436266866079185631622360889460947000004673008984450074907384050 =
      729837960626563034973447922219210496458751274571788410982063813051750573992293620217135118268375916537410309674505 := by
  have h139res : M %
      50146573768178788052474129794447940847106177752156949518799427016153849932925970044007026920994954481783474050 =
      4726004488953657739437190815165369967963566896167685456952258647442068489052196656848460215349009533628350805 :=
    giuga_branch_hundredthirtynine_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113 h127 h131 h137 h139
  have h149sq : M % (149 * 149) = 149 * (149 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 149 hM hsq hderiv h149 (by norm_num)
  have hr1 : (729837960626563034973447922219210496458751274571788410982063813051750573992293620217135118268375916537410309674505 : ℕ) %
      50146573768178788052474129794447940847106177752156949518799427016153849932925970044007026920994954481783474050 =
      4726004488953657739437190815165369967963566896167685456952258647442068489052196656848460215349009533628350805 := by norm_num
  have hr2 : (729837960626563034973447922219210496458751274571788410982063813051750573992293620217135118268375916537410309674505 : ℕ) %
      (149 * 149) = 149 * (149 - 4) := by norm_num
  have hcop : Nat.Coprime 50146573768178788052474129794447940847106177752156949518799427016153849932925970044007026920994954481783474050
      (149 * 149) := by norm_num
  have hlt : (729837960626563034973447922219210496458751274571788410982063813051750573992293620217135118268375916537410309674505 : ℕ) <
      50146573768178788052474129794447940847106177752156949518799427016153849932925970044007026920994954481783474050 * (149 * 149) := by norm_num
  have hstep := giuga_stratum_step M
    (4726004488953657739437190815165369967963566896167685456952258647442068489052196656848460215349009533628350805)
    (50146573768178788052474129794447940847106177752156949518799427016153849932925970044007026920994954481783474050) 149
    (729837960626563034973447922219210496458751274571788410982063813051750573992293620217135118268375916537410309674505)
    h139res h149sq hr1 hr2 hcop hlt
  have hL : 50146573768178788052474129794447940847106177752156949518799427016153849932925970044007026920994954481783474050 * (149 * 149) =
      1113304084227337273552978155566538734746604252275636436266866079185631622360889460947000004673008984450074907384050 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredfortynine_stratum

theorem giuga_branch_hundredfiftyone_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors)
    (h113 : (113 : ℕ) ∈ M.primeFactors) (h127 : (127 : ℕ) ∈ M.primeFactors)
    (h131 : (131 : ℕ) ∈ M.primeFactors) (h137 : (137 : ℕ) ∈ M.primeFactors)
    (h139 : (139 : ℕ) ∈ M.primeFactors) (h149 : (149 : ℕ) ∈ M.primeFactors)
    (h151 : (151 : ℕ) ∈ M.primeFactors) :
    M % 25384446424467517174281454925072649690957323556136786383320813471511586621450640599052547106549277854446157963263724050 =
      10761927116102068649198060299628382620557135453770873581366509585221367012314349823133919180287573219610961465083901805 := by
  have h149res : M %
      1113304084227337273552978155566538734746604252275636436266866079185631622360889460947000004673008984450074907384050 =
      729837960626563034973447922219210496458751274571788410982063813051750573992293620217135118268375916537410309674505 :=
    giuga_branch_hundredfortynine_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113 h127 h131 h137 h139 h149
  have h151sq : M % (151 * 151) = 151 * (151 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 151 hM hsq hderiv h151 (by norm_num)
  have hr1 : (10761927116102068649198060299628382620557135453770873581366509585221367012314349823133919180287573219610961465083901805 : ℕ) %
      1113304084227337273552978155566538734746604252275636436266866079185631622360889460947000004673008984450074907384050 =
      729837960626563034973447922219210496458751274571788410982063813051750573992293620217135118268375916537410309674505 := by norm_num
  have hr2 : (10761927116102068649198060299628382620557135453770873581366509585221367012314349823133919180287573219610961465083901805 : ℕ) %
      (151 * 151) = 151 * (151 - 4) := by norm_num
  have hcop : Nat.Coprime 1113304084227337273552978155566538734746604252275636436266866079185631622360889460947000004673008984450074907384050
      (151 * 151) := by norm_num
  have hlt : (10761927116102068649198060299628382620557135453770873581366509585221367012314349823133919180287573219610961465083901805 : ℕ) <
      1113304084227337273552978155566538734746604252275636436266866079185631622360889460947000004673008984450074907384050 * (151 * 151) := by norm_num
  have hstep := giuga_stratum_step M
    (729837960626563034973447922219210496458751274571788410982063813051750573992293620217135118268375916537410309674505)
    (1113304084227337273552978155566538734746604252275636436266866079185631622360889460947000004673008984450074907384050) 151
    (10761927116102068649198060299628382620557135453770873581366509585221367012314349823133919180287573219610961465083901805)
    h149res h151sq hr1 hr2 hcop hlt
  have hL : 1113304084227337273552978155566538734746604252275636436266866079185631622360889460947000004673008984450074907384050 * (151 * 151) =
      25384446424467517174281454925072649690957323556136786383320813471511586621450640599052547106549277854446157963263724050 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredfiftyone_stratum

theorem giuga_branch_hundredfiftyseven_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors)
    (h113 : (113 : ℕ) ∈ M.primeFactors) (h127 : (127 : ℕ) ∈ M.primeFactors)
    (h131 : (131 : ℕ) ∈ M.primeFactors) (h137 : (137 : ℕ) ∈ M.primeFactors)
    (h139 : (139 : ℕ) ∈ M.primeFactors) (h149 : (149 : ℕ) ∈ M.primeFactors)
    (h151 : (151 : ℕ) ∈ M.primeFactors) (h157 : (157 : ℕ) ∈ M.primeFactors) :
    M % 625701219916699830828863582448115742232407068335215647562474731259289098632136840126046233629333149834243347636487534108450 =
      163435828007837977636673204867917347093003806189862401609400763639176816035911538526523432191144538400143975928956939335705 := by
  have h151res : M %
      25384446424467517174281454925072649690957323556136786383320813471511586621450640599052547106549277854446157963263724050 =
      10761927116102068649198060299628382620557135453770873581366509585221367012314349823133919180287573219610961465083901805 :=
    giuga_branch_hundredfiftyone_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113 h127 h131 h137 h139 h149 h151
  have h157sq : M % (157 * 157) = 157 * (157 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 157 hM hsq hderiv h157 (by norm_num)
  have hr1 : (163435828007837977636673204867917347093003806189862401609400763639176816035911538526523432191144538400143975928956939335705 : ℕ) %
      25384446424467517174281454925072649690957323556136786383320813471511586621450640599052547106549277854446157963263724050 =
      10761927116102068649198060299628382620557135453770873581366509585221367012314349823133919180287573219610961465083901805 := by norm_num
  have hr2 : (163435828007837977636673204867917347093003806189862401609400763639176816035911538526523432191144538400143975928956939335705 : ℕ) %
      (157 * 157) = 157 * (157 - 4) := by norm_num
  have hcop : Nat.Coprime 25384446424467517174281454925072649690957323556136786383320813471511586621450640599052547106549277854446157963263724050
      (157 * 157) := by norm_num
  have hlt : (163435828007837977636673204867917347093003806189862401609400763639176816035911538526523432191144538400143975928956939335705 : ℕ) <
      25384446424467517174281454925072649690957323556136786383320813471511586621450640599052547106549277854446157963263724050 * (157 * 157) := by norm_num
  have hstep := giuga_stratum_step M
    (10761927116102068649198060299628382620557135453770873581366509585221367012314349823133919180287573219610961465083901805)
    (25384446424467517174281454925072649690957323556136786383320813471511586621450640599052547106549277854446157963263724050) 157
    (163435828007837977636673204867917347093003806189862401609400763639176816035911538526523432191144538400143975928956939335705)
    h151res h157sq hr1 hr2 hcop hlt
  have hL : 25384446424467517174281454925072649690957323556136786383320813471511586621450640599052547106549277854446157963263724050 * (157 * 157) =
      625701219916699830828863582448115742232407068335215647562474731259289098632136840126046233629333149834243347636487534108450 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredfiftyseven_stratum

theorem giuga_branch_hundredsixtythree_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors)
    (h113 : (113 : ℕ) ∈ M.primeFactors) (h127 : (127 : ℕ) ∈ M.primeFactors)
    (h131 : (131 : ℕ) ∈ M.primeFactors) (h137 : (137 : ℕ) ∈ M.primeFactors)
    (h139 : (139 : ℕ) ∈ M.primeFactors) (h149 : (149 : ℕ) ∈ M.primeFactors)
    (h151 : (151 : ℕ) ∈ M.primeFactors) (h157 : (157 : ℕ) ∈ M.primeFactors)
    (h163 : (163 : ℕ) ∈ M.primeFactors) :
    M % 16624255711966797805292076522063987155372823398598344540087391134828052061557243705308922381297752457946011503353837293727408050 =
      12603663108610092530363435814457263313134468581282438651252537912519499490563168282197475807427848781649563895417697356485844055 := by
  have h157res : M %
      625701219916699830828863582448115742232407068335215647562474731259289098632136840126046233629333149834243347636487534108450 =
      163435828007837977636673204867917347093003806189862401609400763639176816035911538526523432191144538400143975928956939335705 :=
    giuga_branch_hundredfiftyseven_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113 h127 h131 h137 h139 h149 h151 h157
  have h163sq : M % (163 * 163) = 163 * (163 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 163 hM hsq hderiv h163 (by norm_num)
  have hr1 : (12603663108610092530363435814457263313134468581282438651252537912519499490563168282197475807427848781649563895417697356485844055 : ℕ) %
      625701219916699830828863582448115742232407068335215647562474731259289098632136840126046233629333149834243347636487534108450 =
      163435828007837977636673204867917347093003806189862401609400763639176816035911538526523432191144538400143975928956939335705 := by norm_num
  have hr2 : (12603663108610092530363435814457263313134468581282438651252537912519499490563168282197475807427848781649563895417697356485844055 : ℕ) %
      (163 * 163) = 163 * (163 - 4) := by norm_num
  have hcop : Nat.Coprime 625701219916699830828863582448115742232407068335215647562474731259289098632136840126046233629333149834243347636487534108450
      (163 * 163) := by norm_num
  have hlt : (12603663108610092530363435814457263313134468581282438651252537912519499490563168282197475807427848781649563895417697356485844055 : ℕ) <
      625701219916699830828863582448115742232407068335215647562474731259289098632136840126046233629333149834243347636487534108450 * (163 * 163) := by norm_num
  have hstep := giuga_stratum_step M
    (163435828007837977636673204867917347093003806189862401609400763639176816035911538526523432191144538400143975928956939335705)
    (625701219916699830828863582448115742232407068335215647562474731259289098632136840126046233629333149834243347636487534108450) 163
    (12603663108610092530363435814457263313134468581282438651252537912519499490563168282197475807427848781649563895417697356485844055)
    h157res h163sq hr1 hr2 hcop hlt
  have hL : 625701219916699830828863582448115742232407068335215647562474731259289098632136840126046233629333149834243347636487534108450 * (163 * 163) =
      16624255711966797805292076522063987155372823398598344540087391134828052061557243705308922381297752457946011503353837293727408050 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredsixtythree_stratum

theorem giuga_branch_hundredsixtyseven_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors)
    (h113 : (113 : ℕ) ∈ M.primeFactors) (h127 : (127 : ℕ) ∈ M.primeFactors)
    (h131 : (131 : ℕ) ∈ M.primeFactors) (h137 : (137 : ℕ) ∈ M.primeFactors)
    (h139 : (139 : ℕ) ∈ M.primeFactors) (h149 : (149 : ℕ) ∈ M.primeFactors)
    (h151 : (151 : ℕ) ∈ M.primeFactors) (h157 : (157 : ℕ) ∈ M.primeFactors)
    (h163 : (163 : ℕ) ∈ M.primeFactors) (h167 : (167 : ℕ) ∈ M.primeFactors) :
    M % 463633867551042023991790722123842537776192671763509230878497251359219543944769969697360536292013018299656314817035168284763683106450 =
      230208672506712859302409747036834487403760620068972559285241357581876556395873716755694845689637406133960070850836002703599905112405 := by
  have h163res : M %
      16624255711966797805292076522063987155372823398598344540087391134828052061557243705308922381297752457946011503353837293727408050 =
      12603663108610092530363435814457263313134468581282438651252537912519499490563168282197475807427848781649563895417697356485844055 :=
    giuga_branch_hundredsixtythree_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113 h127 h131 h137 h139 h149 h151 h157 h163
  have h167sq : M % (167 * 167) = 167 * (167 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 167 hM hsq hderiv h167 (by norm_num)
  have hr1 : (230208672506712859302409747036834487403760620068972559285241357581876556395873716755694845689637406133960070850836002703599905112405 : ℕ) %
      16624255711966797805292076522063987155372823398598344540087391134828052061557243705308922381297752457946011503353837293727408050 =
      12603663108610092530363435814457263313134468581282438651252537912519499490563168282197475807427848781649563895417697356485844055 := by norm_num
  have hr2 : (230208672506712859302409747036834487403760620068972559285241357581876556395873716755694845689637406133960070850836002703599905112405 : ℕ) %
      (167 * 167) = 167 * (167 - 4) := by norm_num
  have hcop : Nat.Coprime 16624255711966797805292076522063987155372823398598344540087391134828052061557243705308922381297752457946011503353837293727408050
      (167 * 167) := by norm_num
  have hlt : (230208672506712859302409747036834487403760620068972559285241357581876556395873716755694845689637406133960070850836002703599905112405 : ℕ) <
      16624255711966797805292076522063987155372823398598344540087391134828052061557243705308922381297752457946011503353837293727408050 * (167 * 167) := by norm_num
  have hstep := giuga_stratum_step M
    (12603663108610092530363435814457263313134468581282438651252537912519499490563168282197475807427848781649563895417697356485844055)
    (16624255711966797805292076522063987155372823398598344540087391134828052061557243705308922381297752457946011503353837293727408050) 167
    (230208672506712859302409747036834487403760620068972559285241357581876556395873716755694845689637406133960070850836002703599905112405)
    h163res h167sq hr1 hr2 hcop hlt
  have hL : 16624255711966797805292076522063987155372823398598344540087391134828052061557243705308922381297752457946011503353837293727408050 * (167 * 167) =
      463633867551042023991790722123842537776192671763509230878497251359219543944769969697360536292013018299656314817035168284763683106450 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredsixtyseven_stratum

theorem giuga_branch_hundredseventythree_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors)
    (h113 : (113 : ℕ) ∈ M.primeFactors) (h127 : (127 : ℕ) ∈ M.primeFactors)
    (h131 : (131 : ℕ) ∈ M.primeFactors) (h137 : (137 : ℕ) ∈ M.primeFactors)
    (h139 : (139 : ℕ) ∈ M.primeFactors) (h149 : (149 : ℕ) ∈ M.primeFactors)
    (h151 : (151 : ℕ) ∈ M.primeFactors) (h157 : (157 : ℕ) ∈ M.primeFactors)
    (h163 : (163 : ℕ) ∈ M.primeFactors) (h167 : (167 : ℕ) ∈ M.primeFactors)
    (h173 : (173 : ℕ) ∈ M.primeFactors) :
    M % 13876098021935136736050304522444483313103670473210067770962544235930081730723020423072303490683657624690413846159045551594692271692942050 =
      11533122664004677059655096622577619961670196470737361090661904368918168032182548869938599035109513467610084791144600647086200217178056155 := by
  have h167res : M %
      463633867551042023991790722123842537776192671763509230878497251359219543944769969697360536292013018299656314817035168284763683106450 =
      230208672506712859302409747036834487403760620068972559285241357581876556395873716755694845689637406133960070850836002703599905112405 :=
    giuga_branch_hundredsixtyseven_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113 h127 h131 h137 h139 h149 h151 h157 h163 h167
  have h173sq : M % (173 * 173) = 173 * (173 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 173 hM hsq hderiv h173 (by norm_num)
  have hr1 : (11533122664004677059655096622577619961670196470737361090661904368918168032182548869938599035109513467610084791144600647086200217178056155 : ℕ) %
      463633867551042023991790722123842537776192671763509230878497251359219543944769969697360536292013018299656314817035168284763683106450 =
      230208672506712859302409747036834487403760620068972559285241357581876556395873716755694845689637406133960070850836002703599905112405 := by norm_num
  have hr2 : (11533122664004677059655096622577619961670196470737361090661904368918168032182548869938599035109513467610084791144600647086200217178056155 : ℕ) %
      (173 * 173) = 173 * (173 - 4) := by norm_num
  have hcop : Nat.Coprime 463633867551042023991790722123842537776192671763509230878497251359219543944769969697360536292013018299656314817035168284763683106450
      (173 * 173) := by norm_num
  have hlt : (11533122664004677059655096622577619961670196470737361090661904368918168032182548869938599035109513467610084791144600647086200217178056155 : ℕ) <
      463633867551042023991790722123842537776192671763509230878497251359219543944769969697360536292013018299656314817035168284763683106450 * (173 * 173) := by norm_num
  have hstep := giuga_stratum_step M
    (230208672506712859302409747036834487403760620068972559285241357581876556395873716755694845689637406133960070850836002703599905112405)
    (463633867551042023991790722123842537776192671763509230878497251359219543944769969697360536292013018299656314817035168284763683106450) 173
    (11533122664004677059655096622577619961670196470737361090661904368918168032182548869938599035109513467610084791144600647086200217178056155)
    h167res h173sq hr1 hr2 hcop hlt
  have hL : 463633867551042023991790722123842537776192671763509230878497251359219543944769969697360536292013018299656314817035168284763683106450 * (173 * 173) =
      13876098021935136736050304522444483313103670473210067770962544235930081730723020423072303490683657624690413846159045551594692271692942050 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredseventythree_stratum

theorem giuga_branch_hundredseventynine_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors)
    (h113 : (113 : ℕ) ∈ M.primeFactors) (h127 : (127 : ℕ) ∈ M.primeFactors)
    (h131 : (131 : ℕ) ∈ M.primeFactors) (h137 : (137 : ℕ) ∈ M.primeFactors)
    (h139 : (139 : ℕ) ∈ M.primeFactors) (h149 : (149 : ℕ) ∈ M.primeFactors)
    (h151 : (151 : ℕ) ∈ M.primeFactors) (h157 : (157 : ℕ) ∈ M.primeFactors)
    (h163 : (163 : ℕ) ∈ M.primeFactors) (h167 : (167 : ℕ) ∈ M.primeFactors)
    (h173 : (173 : ℕ) ∈ M.primeFactors) (h179 : (179 : ℕ) ∈ M.primeFactors) :
    M % 444604056720823716159787807203643689835154705632123781449410879863435748734096297375659676144995073952705550044781978518645535077313556224050 =
      140049114360033404617279328337132303215803912612106741305644658333375302994488904658515625427014582261843266620228232307340720606142349224755 := by
  have h173res : M %
      13876098021935136736050304522444483313103670473210067770962544235930081730723020423072303490683657624690413846159045551594692271692942050 =
      11533122664004677059655096622577619961670196470737361090661904368918168032182548869938599035109513467610084791144600647086200217178056155 :=
    giuga_branch_hundredseventythree_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113 h127 h131 h137 h139 h149 h151 h157 h163 h167 h173
  have h179sq : M % (179 * 179) = 179 * (179 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 179 hM hsq hderiv h179 (by norm_num)
  have hr1 : (140049114360033404617279328337132303215803912612106741305644658333375302994488904658515625427014582261843266620228232307340720606142349224755 : ℕ) %
      13876098021935136736050304522444483313103670473210067770962544235930081730723020423072303490683657624690413846159045551594692271692942050 =
      11533122664004677059655096622577619961670196470737361090661904368918168032182548869938599035109513467610084791144600647086200217178056155 := by norm_num
  have hr2 : (140049114360033404617279328337132303215803912612106741305644658333375302994488904658515625427014582261843266620228232307340720606142349224755 : ℕ) %
      (179 * 179) = 179 * (179 - 4) := by norm_num
  have hcop : Nat.Coprime 13876098021935136736050304522444483313103670473210067770962544235930081730723020423072303490683657624690413846159045551594692271692942050
      (179 * 179) := by norm_num
  have hlt : (140049114360033404617279328337132303215803912612106741305644658333375302994488904658515625427014582261843266620228232307340720606142349224755 : ℕ) <
      13876098021935136736050304522444483313103670473210067770962544235930081730723020423072303490683657624690413846159045551594692271692942050 * (179 * 179) := by norm_num
  have hstep := giuga_stratum_step M
    (11533122664004677059655096622577619961670196470737361090661904368918168032182548869938599035109513467610084791144600647086200217178056155)
    (13876098021935136736050304522444483313103670473210067770962544235930081730723020423072303490683657624690413846159045551594692271692942050) 179
    (140049114360033404617279328337132303215803912612106741305644658333375302994488904658515625427014582261843266620228232307340720606142349224755)
    h173res h179sq hr1 hr2 hcop hlt
  have hL : 13876098021935136736050304522444483313103670473210067770962544235930081730723020423072303490683657624690413846159045551594692271692942050 * (179 * 179) =
      444604056720823716159787807203643689835154705632123781449410879863435748734096297375659676144995073952705550044781978518645535077313556224050 := by norm_num
  rw [hL] at hstep
  exact hstep
-- simp.AI include end: giuga_branch_hundredseventynine_stratum

theorem giuga_branch_hundredeightyone_stratum (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors)
    (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors)
    (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors)
    (h19 : (19 : ℕ) ∈ M.primeFactors) (h23 : (23 : ℕ) ∈ M.primeFactors)
    (h29 : (29 : ℕ) ∈ M.primeFactors) (h31 : (31 : ℕ) ∈ M.primeFactors)
    (h37 : (37 : ℕ) ∈ M.primeFactors) (h41 : (41 : ℕ) ∈ M.primeFactors)
    (h43 : (43 : ℕ) ∈ M.primeFactors) (h47 : (47 : ℕ) ∈ M.primeFactors)
    (h53 : (53 : ℕ) ∈ M.primeFactors) (h59 : (59 : ℕ) ∈ M.primeFactors)
    (h61 : (61 : ℕ) ∈ M.primeFactors) (h67 : (67 : ℕ) ∈ M.primeFactors)
    (h71 : (71 : ℕ) ∈ M.primeFactors) (h73 : (73 : ℕ) ∈ M.primeFactors)
    (h79 : (79 : ℕ) ∈ M.primeFactors) (h83 : (83 : ℕ) ∈ M.primeFactors)
    (h89 : (89 : ℕ) ∈ M.primeFactors) (h97 : (97 : ℕ) ∈ M.primeFactors)
    (h101 : (101 : ℕ) ∈ M.primeFactors) (h103 : (103 : ℕ) ∈ M.primeFactors)
    (h107 : (107 : ℕ) ∈ M.primeFactors) (h109 : (109 : ℕ) ∈ M.primeFactors)
    (h113 : (113 : ℕ) ∈ M.primeFactors) (h127 : (127 : ℕ) ∈ M.primeFactors)
    (h131 : (131 : ℕ) ∈ M.primeFactors) (h137 : (137 : ℕ) ∈ M.primeFactors)
    (h139 : (139 : ℕ) ∈ M.primeFactors) (h149 : (149 : ℕ) ∈ M.primeFactors)
    (h151 : (151 : ℕ) ∈ M.primeFactors) (h157 : (157 : ℕ) ∈ M.primeFactors)
    (h163 : (163 : ℕ) ∈ M.primeFactors) (h167 : (167 : ℕ) ∈ M.primeFactors)
    (h173 : (173 : ℕ) ∈ M.primeFactors) (h179 : (179 : ℕ) ∈ M.primeFactors)
    (h181 : (181 : ℕ) ∈ M.primeFactors) :
    M % 14565673502230905765110808351798570922689503311214007204064149835206018564277728798323986650186183617764586525017102398249346374667869415456102050 =
      9203444023235410957912224888443761511890918210497574382744110857831453374098787844580813811826825045403266729193607183568269916820996756187059755 := by
  have h179res : M %
      444604056720823716159787807203643689835154705632123781449410879863435748734096297375659676144995073952705550044781978518645535077313556224050 =
      140049114360033404617279328337132303215803912612106741305644658333375302994488904658515625427014582261843266620228232307340720606142349224755 :=
    giuga_branch_hundredseventynine_stratum M hsq hM hodd hderiv h3 h5 h7 h11 h13 h17 h19 h23
      h29 h31 h37 h41 h43 h47 h53 h59 h61 h67 h71 h73 h79 h83 h89 h97 h101 h103 h107 h109 h113 h127 h131 h137 h139 h149 h151 h157 h163 h167 h173 h179
  have h181sq : M % (181 * 181) = 181 * (181 - 4) :=
    giuga_branch_prime_dvd_forces_mod_sq M 181 hM hsq hderiv h181 (by norm_num)
  have hr1 : (9203444023235410957912224888443761511890918210497574382744110857831453374098787844580813811826825045403266729193607183568269916820996756187059755 : ℕ) %
      444604056720823716159787807203643689835154705632123781449410879863435748734096297375659676144995073952705550044781978518645535077313556224050 =
      140049114360033404617279328337132303215803912612106741305644658333375302994488904658515625427014582261843266620228232307340720606142349224755 := by norm_num
  have hr2 : (9203444023235410957912224888443761511890918210497574382744110857831453374098787844580813811826825045403266729193607183568269916820996756187059755 : ℕ) %
      (181 * 181) = 181 * (181 - 4) := by norm_num
  have hcop : Nat.Coprime 444604056720823716159787807203643689835154705632123781449410879863435748734096297375659676144995073952705550044781978518645535077313556224050
      (181 * 181) := by norm_num
  have hlt : (9203444023235410957912224888443761511890918210497574382744110857831453374098787844580813811826825045403266729193607183568269916820996756187059755 : ℕ) <
      444604056720823716159787807203643689835154705632123781449410879863435748734096297375659676144995073952705550044781978518645535077313556224050 * (181 * 181) := by norm_num
  have hstep := giuga_stratum_step M
    (140049114360033404617279328337132303215803912612106741305644658333375302994488904658515625427014582261843266620228232307340720606142349224755)
    (444604056720823716159787807203643689835154705632123781449410879863435748734096297375659676144995073952705550044781978518645535077313556224050) 181
    (9203444023235410957912224888443761511890918210497574382744110857831453374098787844580813811826825045403266729193607183568269916820996756187059755)
    h179res h181sq hr1 hr2 hcop hlt
  have hL : 444604056720823716159787807203643689835154705632123781449410879863435748734096297375659676144995073952705550044781978518645535077313556224050 * (181 * 181) =
      14565673502230905765110808351798570922689503311214007204064149835206018564277728798323986650186183617764586525017102398249346374667869415456102050 := by norm_num
  rw [hL] at hstep
  exact hstep