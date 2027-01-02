theorem giuga_fifth_prime_coefficient (M r p q s t : ℕ) (hM : 12 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hderiv : (∑ x ∈ M.primeFactors, M / x) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors) (hqm : q ∈ M.primeFactors) (hsm : s ∈ M.primeFactors) (htm : t ∈ M.primeFactors)
    (hrp : r ≠ p) (hrq : r ≠ q) (hpq : p ≠ q)
    (hsr : s ≠ r) (hsp : s ≠ p) (hsq' : s ≠ q)
    (htr : t ≠ r) (htp : t ≠ p) (htq : t ≠ q) (hts : t ≠ s)
    (hr3 : 3 ≤ r) (hp5 : 5 ≤ p) (hq7 : 7 ≤ q) (hs11 : 11 ≤ s)
    (hfifth : ∀ x ∈ M.primeFactors, x ≠ r → x ≠ p → x ≠ q → x ≠ s → t ≤ x) :
    1424 * t ≤ 1155 * (M.primeFactors.card - 4) + 4 := by
  have prr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have prp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have prq : Nat.Prime q := Nat.prime_of_mem_primeFactors hqm
  have prs : Nat.Prime s := Nat.prime_of_mem_primeFactors hsm
  have prt : Nat.Prime t := Nat.prime_of_mem_primeFactors htm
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
  have d_r : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have d_p : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have d_q : q ∣ M := Nat.dvd_of_mem_primeFactors hqm
  have d_s : s ∣ M := Nat.dvd_of_mem_primeFactors hsm
  have d_t : t ∣ M := Nat.dvd_of_mem_primeFactors htm
  have d_rp : r * p ∣ M := c_rp.mul_dvd_of_dvd_of_dvd d_r d_p
  have c_rpq : Nat.Coprime (r * p) q := c_rq.mul_left c_pq
  have d_rpq : r * p * q ∣ M := c_rpq.mul_dvd_of_dvd_of_dvd d_rp d_q
  have c_rpqs : Nat.Coprime (r * p * q) s := (c_rs.mul_left c_ps).mul_left c_qs
  have d_rpqs : r * p * q * s ∣ M := c_rpqs.mul_dvd_of_dvd_of_dvd d_rpq d_s
  have c_rpqt : Nat.Coprime (r * p * q) t := (c_rt.mul_left c_pt).mul_left c_qt
  have c_rpqst : Nat.Coprime (r * p * q * s) t := c_rpqt.mul_left c_st
  have d_prod : r * p * q * s * t ∣ M := c_rpqst.mul_dvd_of_dvd_of_dvd d_rpqs d_t
  have hprod_le : r * p * q * s * t ≤ M := Nat.le_of_dvd (by omega) d_prod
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
  have h1155 : 1155 * t ≤ M := by
    calc 1155 * t ≤ (r * p * q * s) * t := Nat.mul_le_mul_right t c1
      _ ≤ M := hprod_le
  have hpEr : p ∈ M.primeFactors.erase r := Finset.mem_erase.mpr ⟨hrp.symm, hp⟩
  have hqEp : q ∈ (M.primeFactors.erase r).erase p :=
    Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_erase.mpr ⟨hrq.symm, hqm⟩⟩
  have hsEpq : s ∈ ((M.primeFactors.erase r).erase p).erase q :=
    Finset.mem_erase.mpr ⟨hsq', Finset.mem_erase.mpr ⟨hsp, Finset.mem_erase.mpr ⟨hsr, hsm⟩⟩⟩
  have htErpqs : t ∈ (((M.primeFactors.erase r).erase p).erase q).erase s :=
    Finset.mem_erase.mpr ⟨hts, Finset.mem_erase.mpr ⟨htq, Finset.mem_erase.mpr ⟨htp, Finset.mem_erase.mpr ⟨htr, htm⟩⟩⟩⟩
  set T : Finset ℕ := (((M.primeFactors.erase r).erase p).erase q).erase s with hT
  have htT : t ∈ T := by
    rw [hT]; exact htErpqs
  have hc1 : (M.primeFactors.erase r).card = M.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hr
  have hc2 : ((M.primeFactors.erase r).erase p).card = (M.primeFactors.erase r).card - 1 :=
    Finset.card_erase_of_mem hpEr
  have hc3 : (((M.primeFactors.erase r).erase p).erase q).card
      = ((M.primeFactors.erase r).erase p).card - 1 :=
    Finset.card_erase_of_mem hqEp
  have hc4 : T.card = (((M.primeFactors.erase r).erase p).erase q).card - 1 := by
    rw [hT]; exact Finset.card_erase_of_mem hsEpq
  have htTpos : 0 < T.card := Finset.card_pos.mpr ⟨t, htT⟩
  have hTcard : T.card = M.primeFactors.card - 4 := by omega
  have e1 : M / r + ∑ x ∈ M.primeFactors.erase r, M / x = ∑ x ∈ M.primeFactors, M / x :=
    Finset.add_sum_erase _ _ hr
  have e2 : M / p + ∑ x ∈ (M.primeFactors.erase r).erase p, M / x = ∑ x ∈ M.primeFactors.erase r, M / x :=
    Finset.add_sum_erase _ _ hpEr
  have e3 : M / q + ∑ x ∈ ((M.primeFactors.erase r).erase p).erase q, M / x
      = ∑ x ∈ (M.primeFactors.erase r).erase p, M / x :=
    Finset.add_sum_erase _ _ hqEp
  have e4 : M / s + ∑ x ∈ T, M / x = ∑ x ∈ ((M.primeFactors.erase r).erase p).erase q, M / x := by
    rw [hT]
    exact Finset.add_sum_erase _ _ hsEpq
  have hsum : M / r + M / p + M / q + M / s + ∑ x ∈ T, M / x = ∑ x ∈ M.primeFactors, M / x := by
    linarith only [e1, e2, e3, e4]
  have hTbound : ∀ x ∈ T, M / x ≤ M / t := by
    intro x hx
    have hx' : x ∈ (((M.primeFactors.erase r).erase p).erase q).erase s := by
      have h := hx
      rw [hT] at h
      exact h
    rcases Finset.mem_erase.mp hx' with ⟨hxs, hx1⟩
    rcases Finset.mem_erase.mp hx1 with ⟨hxq, hx2⟩
    rcases Finset.mem_erase.mp hx2 with ⟨hxp, hx3⟩
    rcases Finset.mem_erase.mp hx3 with ⟨hxr, hxS⟩
    exact Nat.div_le_div_left (hfifth x hxS hxr hxp hxq hxs) prt.pos
  have hsumT_le : ∑ x ∈ T, M / x ≤ T.card * (M / t) := by
    have h := Finset.sum_le_card_nsmul T (fun x => M / x) (M / t) hTbound
    simpa [nsmul_eq_mul] using h
  have hstep1 : M / r ≤ M / 3 := Nat.div_le_div_left hr3 (by norm_num)
  have hstep2 : M / p ≤ M / 5 := Nat.div_le_div_left hp5 (by norm_num)
  have hstep3 : M / q ≤ M / 7 := Nat.div_le_div_left hq7 (by norm_num)
  have hstep4 : M / s ≤ M / 11 := Nat.div_le_div_left hs11 (by norm_num)
  have hA : M / r + M / p + M / q + M / s + ∑ x ∈ T, M / x ≤
      M / 3 + M / 5 + M / 7 + M / 11 + T.card * (M / t) := by
    have hh1 : M / r + M / p + M / q + M / s + ∑ x ∈ T, M / x
        ≤ M / r + M / p + M / q + M / s + T.card * (M / t) :=
      add_le_add (le_refl (((M / r + M / p) + M / q) + M / s)) hsumT_le
    have t1 := add_le_add hstep1 hstep2
    have t2 := add_le_add t1 hstep3
    have t3 := add_le_add t2 hstep4
    have t4 := add_le_add t3 (le_refl (T.card * (M / t)))
    exact le_trans hh1 t4
  have hmain : 2 * M - 4 ≤ M / 3 + M / 5 + M / 7 + M / 11 + T.card * (M / t) := by
    rw [← hderiv, ← hsum]
    exact hA
  have hmult := Nat.mul_le_mul_left (1155 * t) hmain
  have u1 : 1155 * t * (M / 3) ≤ 385 * t * M := by
    have hre : 1155 * t * (M / 3) = 385 * t * (3 * (M / 3)) := by ring
    rw [hre]
    have hm : 3 * (M / 3) ≤ M := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self M 3
    exact Nat.mul_le_mul_left (385 * t) hm
  have u2 : 1155 * t * (M / 5) ≤ 231 * t * M := by
    have hre : 1155 * t * (M / 5) = 231 * t * (5 * (M / 5)) := by ring
    rw [hre]
    have hm : 5 * (M / 5) ≤ M := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self M 5
    exact Nat.mul_le_mul_left (231 * t) hm
  have u3 : 1155 * t * (M / 7) ≤ 165 * t * M := by
    have hre : 1155 * t * (M / 7) = 165 * t * (7 * (M / 7)) := by ring
    rw [hre]
    have hm : 7 * (M / 7) ≤ M := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self M 7
    exact Nat.mul_le_mul_left (165 * t) hm
  have u4 : 1155 * t * (M / 11) ≤ 105 * t * M := by
    have hre : 1155 * t * (M / 11) = 105 * t * (11 * (M / 11)) := by ring
    rw [hre]
    have hm : 11 * (M / 11) ≤ M := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self M 11
    exact Nat.mul_le_mul_left (105 * t) hm
  have u5 : 1155 * t * (T.card * (M / t)) ≤ 1155 * T.card * M := by
    have hre : 1155 * t * (T.card * (M / t)) = 1155 * T.card * (M / t * t) := by ring
    rw [hre]
    exact Nat.mul_le_mul_left (1155 * T.card) (Nat.div_mul_le_self M t)
  have hexp : 1155 * t * (M / 3 + M / 5 + M / 7 + M / 11 + T.card * (M / t))
      = 1155 * t * (M / 3) + 1155 * t * (M / 5) + 1155 * t * (M / 7)
        + 1155 * t * (M / 11) + 1155 * t * (T.card * (M / t)) := by ring
  have htot : 1155 * t * (M / 3 + M / 5 + M / 7 + M / 11 + T.card * (M / t))
      ≤ 385 * t * M + 231 * t * M + 165 * t * M + 105 * t * M + 1155 * T.card * M := by
    rw [hexp]
    linarith only [u1, u2, u3, u4, u5]
  have hcomb : 1155 * t * (2 * M - 4)
      ≤ 385 * t * M + 231 * t * M + 165 * t * M + 105 * t * M + 1155 * T.card * M :=
    le_trans hmult htot
  have h4620 : 4620 * t ≤ 4 * M := by
    have h4 := Nat.mul_le_mul_left 4 h1155
    have he : 4 * (1155 * t) = 4620 * t := by ring
    rwa [he] at h4
  have hcombZ : ((1155 * t * (2 * M - 4) : ℕ) : ℤ)
      ≤ 385 * t * M + 231 * t * M + 165 * t * M + 105 * t * M + 1155 * T.card * M := by
    have h := Nat.cast_le (α := ℤ).mpr hcomb
    push_cast at h
    exact h
  have h4620Z : (4620 : ℤ) * t ≤ 4 * M := by
    have h := Nat.cast_le (α := ℤ).mpr h4620
    push_cast at h
    exact h
  have hLz : ((1155 * t * (2 * M - 4) : ℕ) : ℤ) = (2310 : ℤ) * t * M - 4620 * t := by
    have h4le : 4 ≤ 2 * M := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h4le]
    push_cast
    ring
  have hcombZ' : (2310 : ℤ) * t * M - 4620 * t
      ≤ 385 * t * M + 231 * t * M + 165 * t * M + 105 * t * M + 1155 * T.card * M := by
    have h := hcombZ
    rw [hLz] at h
    exact h
  have hkey : (1424 : ℤ) * t * M ≤ 1155 * T.card * M + 4 * M := by
    have e886 : (385 : ℤ) * t * M + 231 * t * M + 165 * t * M + 105 * t * M = 886 * t * M := by ring
    nlinarith only [hcombZ', h4620Z, e886]
  have hTcZ : (T.card : ℤ) = (M.primeFactors.card : ℤ) - 4 := by
    have h4 : 4 ≤ M.primeFactors.card := by omega
    rw [hTcard]
    rw [Nat.cast_sub h4]
    norm_num
  have hc4' : ((M.primeFactors.card - 4 : ℕ) : ℤ) = (M.primeFactors.card : ℤ) - 4 := by
    have h4 : 4 ≤ M.primeFactors.card := by omega
    rw [Nat.cast_sub h4]
    norm_num
  have hkeyZ : (1424 : ℤ) * t * M ≤ (1155 * ((M.primeFactors.card - 4 : ℕ) : ℤ) + 4) * M := by
    have h := hkey
    rw [hTcZ] at h
    rw [hc4']
    nlinarith only [h]
  have hkeyN : ((1424 * t * M : ℕ) : ℤ) ≤ (((1155 * (M.primeFactors.card - 4) + 4) * M : ℕ) : ℤ) := by
    push_cast
    exact hkeyZ
  have hkeyN' : 1424 * t * M ≤ (1155 * (M.primeFactors.card - 4) + 4) * M :=
    Nat.cast_le.mp hkeyN
  exact Nat.le_of_mul_le_mul_right hkeyN' (by omega : 0 < M)
