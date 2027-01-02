theorem giuga_sixth_prime_coefficient (M r p q s t u : ℕ) (hM : 12 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hderiv : (∑ x ∈ M.primeFactors, M / x) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors) (hqm : q ∈ M.primeFactors)
    (hsm : s ∈ M.primeFactors) (htm : t ∈ M.primeFactors) (hum : u ∈ M.primeFactors)
    (hrp : r ≠ p) (hrq : r ≠ q) (hpq : p ≠ q)
    (hsr : s ≠ r) (hsp : s ≠ p) (hsq' : s ≠ q)
    (htr : t ≠ r) (htp : t ≠ p) (htq : t ≠ q) (hts : t ≠ s)
    (hur : u ≠ r) (hup : u ≠ p) (huq : u ≠ q) (hus : u ≠ s) (hut : u ≠ t)
    (hr3 : 3 ≤ r) (hp5 : 5 ≤ p) (hq7 : 7 ≤ q) (hs11 : 11 ≤ s) (ht13 : 13 ≤ t)
    (hsixth : ∀ x ∈ M.primeFactors, x ≠ r → x ≠ p → x ≠ q → x ≠ s → x ≠ t → u ≤ x) :
    17357 * u ≤ 15015 * (M.primeFactors.card - 5) + 4 := by
  have prr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have prp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have prq : Nat.Prime q := Nat.prime_of_mem_primeFactors hqm
  have prs : Nat.Prime s := Nat.prime_of_mem_primeFactors hsm
  have prt : Nat.Prime t := Nat.prime_of_mem_primeFactors htm
  have pru : Nat.Prime u := Nat.prime_of_mem_primeFactors hum
  have c_rp : Nat.Coprime r p := (Nat.coprime_primes prr prp).mpr hrp
  have c_rq : Nat.Coprime r q := (Nat.coprime_primes prr prq).mpr hrq
  have c_pq : Nat.Coprime p q := (Nat.coprime_primes prp prq).mpr hpq
  have c_rs : Nat.Coprime r s := (Nat.coprime_primes prr prs).mpr hsr.symm
  have c_ps : Nat.Coprime p s := (Nat.coprime_primes prp prs).mpr hsp.symm
  have c_qs : Nat.Coprime q s := (Nat.coprime_primes prq prs).mpr hsq'.symm
  have c_rt : Nat.Coprime r t := (Nat.coprime_primes prr prt).mpr htr.symm
  have c_pt : Nat.Coprime p t := (Nat.coprime_primes prp prt).mpr htp.symm
  have c_qt : Nat.Coprime q t := (Nat.coprime_primes prq prt).mpr htq.symm
  have c_st : Nat.Coprime s t := (Nat.coprime_primes prs prt).mpr hts.symm
  have c_ru : Nat.Coprime r u := (Nat.coprime_primes prr pru).mpr hur.symm
  have c_pu : Nat.Coprime p u := (Nat.coprime_primes prp pru).mpr hup.symm
  have c_qu : Nat.Coprime q u := (Nat.coprime_primes prq pru).mpr huq.symm
  have c_su : Nat.Coprime s u := (Nat.coprime_primes prs pru).mpr hus.symm
  have c_tu : Nat.Coprime t u := (Nat.coprime_primes prt pru).mpr hut.symm
  have d_r : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have d_p : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have d_q : q ∣ M := Nat.dvd_of_mem_primeFactors hqm
  have d_s : s ∣ M := Nat.dvd_of_mem_primeFactors hsm
  have d_t : t ∣ M := Nat.dvd_of_mem_primeFactors htm
  have d_u : u ∣ M := Nat.dvd_of_mem_primeFactors hum
  have d_rp : r * p ∣ M := c_rp.mul_dvd_of_dvd_of_dvd d_r d_p
  have c_rpq : Nat.Coprime (r * p) q := c_rq.mul_left c_pq
  have d_rpq : r * p * q ∣ M := c_rpq.mul_dvd_of_dvd_of_dvd d_rp d_q
  have c_rpqs : Nat.Coprime (r * p * q) s := (c_rs.mul_left c_ps).mul_left c_qs
  have d_rpqs : r * p * q * s ∣ M := c_rpqs.mul_dvd_of_dvd_of_dvd d_rpq d_s
  have c_rpqst : Nat.Coprime (r * p * q * s) t := ((c_rt.mul_left c_pt).mul_left c_qt).mul_left c_st
  have d_rpqst : r * p * q * s * t ∣ M := c_rpqst.mul_dvd_of_dvd_of_dvd d_rpqs d_t
  have c_rpqstu : Nat.Coprime (r * p * q * s * t) u :=
    ((((c_ru.mul_left c_pu).mul_left c_qu).mul_left c_su).mul_left c_tu)
  have d_prod : r * p * q * s * t * u ∣ M := c_rpqstu.mul_dvd_of_dvd_of_dvd d_rpqst d_u
  have hprod_le : r * p * q * s * t * u ≤ M := Nat.le_of_dvd (by omega) d_prod
  have b1 : 105 ≤ r * p * q := by
    have a : 15 ≤ r * p := Nat.mul_le_mul hr3 hp5
    have hb : 105 ≤ r * p * 7 := by
      have hh := Nat.mul_le_mul_right 7 a
      simpa using hh
    exact le_trans hb (Nat.mul_le_mul_left (r * p) hq7)
  have c1 : 1155 ≤ r * p * q * s := by
    have hb : 1155 ≤ r * p * q * 11 := by
      have hh := Nat.mul_le_mul_right 11 b1
      simpa using hh
    exact le_trans hb (Nat.mul_le_mul_left (r * p * q) hs11)
  have c2 : 15015 ≤ r * p * q * s * t := by
    have hb : 15015 ≤ r * p * q * s * 13 := by
      have hh := Nat.mul_le_mul_right 13 c1
      simpa using hh
    exact le_trans hb (Nat.mul_le_mul_left (r * p * q * s) ht13)
  have h15015 : 15015 * u ≤ M := by
    calc 15015 * u ≤ (r * p * q * s * t) * u := Nat.mul_le_mul_right u c2
      _ ≤ M := hprod_le
  have hpEr : p ∈ M.primeFactors.erase r := Finset.mem_erase.mpr ⟨hrp.symm, hp⟩
  have hqEp : q ∈ (M.primeFactors.erase r).erase p :=
    Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_erase.mpr ⟨hrq.symm, hqm⟩⟩
  have hsEpq : s ∈ ((M.primeFactors.erase r).erase p).erase q :=
    Finset.mem_erase.mpr ⟨hsq', Finset.mem_erase.mpr ⟨hsp, Finset.mem_erase.mpr ⟨hsr, hsm⟩⟩⟩
  have htEpqs : t ∈ (((M.primeFactors.erase r).erase p).erase q).erase s :=
    Finset.mem_erase.mpr ⟨hts, Finset.mem_erase.mpr ⟨htq, Finset.mem_erase.mpr ⟨htp, Finset.mem_erase.mpr ⟨htr, htm⟩⟩⟩⟩
  have huEpqst : u ∈ ((((M.primeFactors.erase r).erase p).erase q).erase s).erase t :=
    Finset.mem_erase.mpr ⟨hut, Finset.mem_erase.mpr ⟨hus, Finset.mem_erase.mpr ⟨huq, Finset.mem_erase.mpr ⟨hup, Finset.mem_erase.mpr ⟨hur, hum⟩⟩⟩⟩⟩
  set T : Finset ℕ := ((((M.primeFactors.erase r).erase p).erase q).erase s).erase t with hT
  have huT : u ∈ T := by rw [hT]; exact huEpqst
  have hc1 : (M.primeFactors.erase r).card = M.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hr
  have hc2 : ((M.primeFactors.erase r).erase p).card = (M.primeFactors.erase r).card - 1 :=
    Finset.card_erase_of_mem hpEr
  have hc3 : (((M.primeFactors.erase r).erase p).erase q).card
      = ((M.primeFactors.erase r).erase p).card - 1 :=
    Finset.card_erase_of_mem hqEp
  have hc4 : ((((M.primeFactors.erase r).erase p).erase q).erase s).card
      = (((M.primeFactors.erase r).erase p).erase q).card - 1 :=
    Finset.card_erase_of_mem hsEpq
  have hc5 : T.card = ((((M.primeFactors.erase r).erase p).erase q).erase s).card - 1 := by
    rw [hT]; exact Finset.card_erase_of_mem htEpqs
  have huTpos : 0 < T.card := Finset.card_pos.mpr ⟨u, huT⟩
  have hTcard : T.card = M.primeFactors.card - 5 := by omega
  have e1 : M / r + ∑ x ∈ M.primeFactors.erase r, M / x = ∑ x ∈ M.primeFactors, M / x :=
    Finset.add_sum_erase _ _ hr
  have e2 : M / p + ∑ x ∈ (M.primeFactors.erase r).erase p, M / x = ∑ x ∈ M.primeFactors.erase r, M / x :=
    Finset.add_sum_erase _ _ hpEr
  have e3 : M / q + ∑ x ∈ ((M.primeFactors.erase r).erase p).erase q, M / x
      = ∑ x ∈ (M.primeFactors.erase r).erase p, M / x :=
    Finset.add_sum_erase _ _ hqEp
  have e4 : M / s + ∑ x ∈ (((M.primeFactors.erase r).erase p).erase q).erase s, M / x
      = ∑ x ∈ ((M.primeFactors.erase r).erase p).erase q, M / x :=
    Finset.add_sum_erase _ _ hsEpq
  have e5 : M / t + ∑ x ∈ T, M / x
      = ∑ x ∈ (((M.primeFactors.erase r).erase p).erase q).erase s, M / x := by
    rw [hT]; exact Finset.add_sum_erase _ _ htEpqs
  have hsum : M / r + M / p + M / q + M / s + M / t + ∑ x ∈ T, M / x
      = ∑ x ∈ M.primeFactors, M / x := by
    linarith only [e1, e2, e3, e4, e5]
  have hTbound : ∀ x ∈ T, M / x ≤ M / u := by
    intro x hx
    have hx' : x ∈ ((((M.primeFactors.erase r).erase p).erase q).erase s).erase t := by
      have h := hx
      rw [hT] at h
      exact h
    rcases Finset.mem_erase.mp hx' with ⟨hxt, hx1⟩
    rcases Finset.mem_erase.mp hx1 with ⟨hxs, hx2⟩
    rcases Finset.mem_erase.mp hx2 with ⟨hxq, hx3⟩
    rcases Finset.mem_erase.mp hx3 with ⟨hxp, hx4⟩
    rcases Finset.mem_erase.mp hx4 with ⟨hxr, hxS⟩
    exact Nat.div_le_div_left (hsixth x hxS hxr hxp hxq hxs hxt) pru.pos
  have hsumT_le : ∑ x ∈ T, M / x ≤ T.card * (M / u) := by
    have h := Finset.sum_le_card_nsmul T (fun x => M / x) (M / u) hTbound
    simpa [nsmul_eq_mul] using h
  have hstep1 : M / r ≤ M / 3 := Nat.div_le_div_left hr3 (by norm_num)
  have hstep2 : M / p ≤ M / 5 := Nat.div_le_div_left hp5 (by norm_num)
  have hstep3 : M / q ≤ M / 7 := Nat.div_le_div_left hq7 (by norm_num)
  have hstep4 : M / s ≤ M / 11 := Nat.div_le_div_left hs11 (by norm_num)
  have hstep5 : M / t ≤ M / 13 := Nat.div_le_div_left ht13 (by norm_num)
  have hA : M / r + M / p + M / q + M / s + M / t + ∑ x ∈ T, M / x ≤
      M / 3 + M / 5 + M / 7 + M / 11 + M / 13 + T.card * (M / u) := by
    have hh1 : M / r + M / p + M / q + M / s + M / t + ∑ x ∈ T, M / x
        ≤ M / r + M / p + M / q + M / s + M / t + T.card * (M / u) :=
      add_le_add (le_refl ((((M / r + M / p) + M / q) + M / s) + M / t)) hsumT_le
    have t1 := add_le_add hstep1 hstep2
    have t2 := add_le_add t1 hstep3
    have t3 := add_le_add t2 hstep4
    have t4 := add_le_add t3 hstep5
    have t5 := add_le_add t4 (le_refl (T.card * (M / u)))
    exact le_trans hh1 t5
  have hmain : 2 * M - 4 ≤ M / 3 + M / 5 + M / 7 + M / 11 + M / 13 + T.card * (M / u) := by
    rw [← hderiv, ← hsum]
    exact hA
  have hmult := Nat.mul_le_mul_left (15015 * u) hmain
  have u1 : 15015 * u * (M / 3) ≤ 5005 * u * M := by
    have hre : 15015 * u * (M / 3) = 5005 * u * (3 * (M / 3)) := by ring
    rw [hre]
    have hm : 3 * (M / 3) ≤ M := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self M 3
    exact Nat.mul_le_mul_left (5005 * u) hm
  have u2 : 15015 * u * (M / 5) ≤ 3003 * u * M := by
    have hre : 15015 * u * (M / 5) = 3003 * u * (5 * (M / 5)) := by ring
    rw [hre]
    have hm : 5 * (M / 5) ≤ M := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self M 5
    exact Nat.mul_le_mul_left (3003 * u) hm
  have u3 : 15015 * u * (M / 7) ≤ 2145 * u * M := by
    have hre : 15015 * u * (M / 7) = 2145 * u * (7 * (M / 7)) := by ring
    rw [hre]
    have hm : 7 * (M / 7) ≤ M := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self M 7
    exact Nat.mul_le_mul_left (2145 * u) hm
  have u4 : 15015 * u * (M / 11) ≤ 1365 * u * M := by
    have hre : 15015 * u * (M / 11) = 1365 * u * (11 * (M / 11)) := by ring
    rw [hre]
    have hm : 11 * (M / 11) ≤ M := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self M 11
    exact Nat.mul_le_mul_left (1365 * u) hm
  have u5 : 15015 * u * (M / 13) ≤ 1155 * u * M := by
    have hre : 15015 * u * (M / 13) = 1155 * u * (13 * (M / 13)) := by ring
    rw [hre]
    have hm : 13 * (M / 13) ≤ M := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self M 13
    exact Nat.mul_le_mul_left (1155 * u) hm
  have u6 : 15015 * u * (T.card * (M / u)) ≤ 15015 * T.card * M := by
    have hre : 15015 * u * (T.card * (M / u)) = 15015 * T.card * (M / u * u) := by ring
    rw [hre]
    exact Nat.mul_le_mul_left (15015 * T.card) (Nat.div_mul_le_self M u)
  have hexp : 15015 * u * (M / 3 + M / 5 + M / 7 + M / 11 + M / 13 + T.card * (M / u))
      = 15015 * u * (M / 3) + 15015 * u * (M / 5) + 15015 * u * (M / 7)
        + 15015 * u * (M / 11) + 15015 * u * (M / 13) + 15015 * u * (T.card * (M / u)) := by ring
  have htot : 15015 * u * (M / 3 + M / 5 + M / 7 + M / 11 + M / 13 + T.card * (M / u))
      ≤ 5005 * u * M + 3003 * u * M + 2145 * u * M + 1365 * u * M + 1155 * u * M
        + 15015 * T.card * M := by
    rw [hexp]
    linarith only [u1, u2, u3, u4, u5, u6]
  have hcomb : 15015 * u * (2 * M - 4)
      ≤ 5005 * u * M + 3003 * u * M + 2145 * u * M + 1365 * u * M + 1155 * u * M
        + 15015 * T.card * M :=
    le_trans hmult htot
  have h60060 : 60060 * u ≤ 4 * M := by
    have h4 := Nat.mul_le_mul_left 4 h15015
    have he : 4 * (15015 * u) = 60060 * u := by ring
    rwa [he] at h4
  have hcombZ : ((15015 * u * (2 * M - 4) : ℕ) : ℤ)
      ≤ 5005 * u * M + 3003 * u * M + 2145 * u * M + 1365 * u * M + 1155 * u * M
        + 15015 * T.card * M := by
    have h := Nat.cast_le (α := ℤ).mpr hcomb
    push_cast at h
    exact h
  have h60060Z : (60060 : ℤ) * u ≤ 4 * M := by
    have h := Nat.cast_le (α := ℤ).mpr h60060
    push_cast at h
    exact h
  have hLz : ((15015 * u * (2 * M - 4) : ℕ) : ℤ) = (30030 : ℤ) * u * M - 60060 * u := by
    have h4le : 4 ≤ 2 * M := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h4le]
    push_cast
    ring
  have hcombZ' : (30030 : ℤ) * u * M - 60060 * u
      ≤ 5005 * u * M + 3003 * u * M + 2145 * u * M + 1365 * u * M + 1155 * u * M
        + 15015 * T.card * M := by
    have h := hcombZ
    rw [hLz] at h
    exact h
  have hkey : (17357 : ℤ) * u * M ≤ 15015 * T.card * M + 4 * M := by
    have e12673 : (5005 : ℤ) * u * M + 3003 * u * M + 2145 * u * M + 1365 * u * M
        + 1155 * u * M = 12673 * u * M := by ring
    nlinarith only [hcombZ', h60060Z, e12673]
  have hTcZ : (T.card : ℤ) = (M.primeFactors.card : ℤ) - 5 := by
    have h5 : 5 ≤ M.primeFactors.card := by omega
    rw [hTcard]
    rw [Nat.cast_sub h5]
    norm_num
  have hc5' : ((M.primeFactors.card - 5 : ℕ) : ℤ) = (M.primeFactors.card : ℤ) - 5 := by
    have h5 : 5 ≤ M.primeFactors.card := by omega
    rw [Nat.cast_sub h5]
    norm_num
  have hkeyZ : (17357 : ℤ) * u * M ≤ (15015 * ((M.primeFactors.card - 5 : ℕ) : ℤ) + 4) * M := by
    have h := hkey
    rw [hTcZ] at h
    rw [hc5']
    nlinarith only [h]
  have hkeyN : ((17357 * u * M : ℕ) : ℤ) ≤ (((15015 * (M.primeFactors.card - 5) + 4) * M : ℕ) : ℤ) := by
    push_cast
    exact hkeyZ
  have hkeyN' : 17357 * u * M ≤ (15015 * (M.primeFactors.card - 5) + 4) * M :=
    Nat.cast_le.mp hkeyN
  exact Nat.le_of_mul_le_mul_right hkeyN' (by omega : 0 < M)
