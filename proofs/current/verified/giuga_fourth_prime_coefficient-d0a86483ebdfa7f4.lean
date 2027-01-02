theorem giuga_fourth_prime_coefficient (M r p q s : ℕ) (hM : 12 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hderiv : (∑ x ∈ M.primeFactors, M / x) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors) (hqm : q ∈ M.primeFactors) (hsm : s ∈ M.primeFactors)
    (hrp : r ≠ p) (hrq : r ≠ q) (hpq : p ≠ q)
    (hsr : s ≠ r) (hsp : s ≠ p) (hsq' : s ≠ q)
    (hr3 : 3 ≤ r) (hp5 : 5 ≤ p) (hq7 : 7 ≤ q)
    (hfourth : ∀ x ∈ M.primeFactors, x ≠ r → x ≠ p → x ≠ q → s ≤ x) :
    139 * s ≤ 105 * (M.primeFactors.card - 3) + 4 := by
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hqm
  have hps : Nat.Prime s := Nat.prime_of_mem_primeFactors hsm
  have c_rp : Nat.Coprime r p := (Nat.coprime_primes hpr hpp).mpr hrp
  have c_rq : Nat.Coprime r q := (Nat.coprime_primes hpr hpqp).mpr hrq
  have c_pq : Nat.Coprime p q := (Nat.coprime_primes hpp hpqp).mpr hpq
  have c_rs : Nat.Coprime r s := (Nat.coprime_primes hpr hps).mpr hsr.symm
  have c_ps : Nat.Coprime p s := (Nat.coprime_primes hpp hps).mpr hsp.symm
  have c_qs : Nat.Coprime q s := (Nat.coprime_primes hpqp hps).mpr hsq'.symm
  have d_r : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have d_p : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have d_q : q ∣ M := Nat.dvd_of_mem_primeFactors hqm
  have d_s : s ∣ M := Nat.dvd_of_mem_primeFactors hsm
  have d_rp : r * p ∣ M := c_rp.mul_dvd_of_dvd_of_dvd d_r d_p
  have c_rpq : Nat.Coprime (r * p) q := c_rq.mul_left c_pq
  have d_rpq : r * p * q ∣ M := c_rpq.mul_dvd_of_dvd_of_dvd d_rp d_q
  have c_rpq2 : Nat.Coprime (r * p * q) s := (c_rs.mul_left c_ps).mul_left c_qs
  have d_prod : r * p * q * s ∣ M := c_rpq2.mul_dvd_of_dvd_of_dvd d_rpq d_s
  have hprod_le : r * p * q * s ≤ M := Nat.le_of_dvd (by omega) d_prod
  have h105 : 105 * s ≤ M := by
    have a : 15 ≤ r * p := Nat.mul_le_mul hr3 hp5
    have b : 105 ≤ r * p * 7 := by
      have hb := Nat.mul_le_mul_right 7 a
      simpa using hb
    have h1 : 105 ≤ r * p * q := le_trans b (Nat.mul_le_mul_left (r * p) hq7)
    calc 105 * s ≤ (r * p * q) * s := Nat.mul_le_mul_right s h1
      _ ≤ M := hprod_le
  have hpEr : p ∈ M.primeFactors.erase r := Finset.mem_erase.mpr ⟨hrp.symm, hp⟩
  have hqEp : q ∈ (M.primeFactors.erase r).erase p :=
    Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_erase.mpr ⟨hrq.symm, hqm⟩⟩
  have hsErp : s ∈ (M.primeFactors.erase r).erase p :=
    Finset.mem_erase.mpr ⟨hsp, Finset.mem_erase.mpr ⟨hsr, hsm⟩⟩
  set T : Finset ℕ := ((M.primeFactors.erase r).erase p).erase q with hT
  have hsT : s ∈ T := by
    rw [hT]; exact Finset.mem_erase.mpr ⟨hsq', hsErp⟩
  have hc1 : (M.primeFactors.erase r).card = M.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hr
  have hc2 : ((M.primeFactors.erase r).erase p).card = (M.primeFactors.erase r).card - 1 :=
    Finset.card_erase_of_mem hpEr
  have hc3 : T.card = ((M.primeFactors.erase r).erase p).card - 1 := by
    rw [hT]; exact Finset.card_erase_of_mem hqEp
  have hsTpos : 0 < T.card := Finset.card_pos.mpr ⟨s, hsT⟩
  have hTcard : T.card = M.primeFactors.card - 3 := by omega
  have e1 : M / r + ∑ x ∈ M.primeFactors.erase r, M / x = ∑ x ∈ M.primeFactors, M / x :=
    Finset.add_sum_erase _ _ hr
  have e2 : M / p + ∑ x ∈ (M.primeFactors.erase r).erase p, M / x = ∑ x ∈ M.primeFactors.erase r, M / x :=
    Finset.add_sum_erase _ _ hpEr
  have e3 : M / q + ∑ x ∈ T, M / x = ∑ x ∈ (M.primeFactors.erase r).erase p, M / x := by
    rw [hT]
    exact Finset.add_sum_erase _ _ hqEp
  have hsum : M / r + M / p + M / q + ∑ x ∈ T, M / x = ∑ x ∈ M.primeFactors, M / x := by
    linarith only [e1, e2, e3]
  have hTbound : ∀ x ∈ T, M / x ≤ M / s := by
    intro x hx
    have hx' : x ∈ ((M.primeFactors.erase r).erase p).erase q := by
      have h := hx
      rw [hT] at h
      exact h
    rcases Finset.mem_erase.mp hx' with ⟨hxq, hx2⟩
    rcases Finset.mem_erase.mp hx2 with ⟨hxp, hx3⟩
    rcases Finset.mem_erase.mp hx3 with ⟨hxr, hxS⟩
    exact Nat.div_le_div_left (hfourth x hxS hxr hxp hxq) hps.pos
  have hsumT_le : ∑ x ∈ T, M / x ≤ T.card * (M / s) := by
    have h := Finset.sum_le_card_nsmul T (fun x => M / x) (M / s) hTbound
    simpa [nsmul_eq_mul] using h
  have hstep1 : M / r ≤ M / 3 := Nat.div_le_div_left hr3 (by norm_num)
  have hstep2 : M / p ≤ M / 5 := Nat.div_le_div_left hp5 (by norm_num)
  have hstep3 : M / q ≤ M / 7 := Nat.div_le_div_left hq7 (by norm_num)
  have hA : M / r + M / p + M / q + ∑ x ∈ T, M / x ≤
      M / 3 + M / 5 + M / 7 + T.card * (M / s) := by
    have hh1 : M / r + M / p + M / q + ∑ x ∈ T, M / x
        ≤ M / r + M / p + M / q + T.card * (M / s) :=
      add_le_add (le_refl (M / r + M / p + M / q)) hsumT_le
    have t1 := add_le_add hstep1 hstep2
    have t2 := add_le_add t1 hstep3
    have t3 := add_le_add t2 (le_refl (T.card * (M / s)))
    exact le_trans hh1 t3
  have hmain : 2 * M - 4 ≤ M / 3 + M / 5 + M / 7 + T.card * (M / s) := by
    rw [← hderiv, ← hsum]
    exact hA
  have hmult := Nat.mul_le_mul_left (105 * s) hmain
  have u1 : 105 * s * (M / 3) ≤ 35 * s * M := by
    have hre : 105 * s * (M / 3) = 35 * s * (3 * (M / 3)) := by ring
    rw [hre]
    have hm : 3 * (M / 3) ≤ M := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self M 3
    exact Nat.mul_le_mul_left (35 * s) hm
  have u2 : 105 * s * (M / 5) ≤ 21 * s * M := by
    have hre : 105 * s * (M / 5) = 21 * s * (5 * (M / 5)) := by ring
    rw [hre]
    have hm : 5 * (M / 5) ≤ M := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self M 5
    exact Nat.mul_le_mul_left (21 * s) hm
  have u3 : 105 * s * (M / 7) ≤ 15 * s * M := by
    have hre : 105 * s * (M / 7) = 15 * s * (7 * (M / 7)) := by ring
    rw [hre]
    have hm : 7 * (M / 7) ≤ M := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self M 7
    exact Nat.mul_le_mul_left (15 * s) hm
  have u4 : 105 * s * (T.card * (M / s)) ≤ 105 * T.card * M := by
    have hre : 105 * s * (T.card * (M / s)) = 105 * T.card * (M / s * s) := by ring
    rw [hre]
    exact Nat.mul_le_mul_left (105 * T.card) (Nat.div_mul_le_self M s)
  have hexp : 105 * s * (M / 3 + M / 5 + M / 7 + T.card * (M / s))
      = 105 * s * (M / 3) + 105 * s * (M / 5) + 105 * s * (M / 7) + 105 * s * (T.card * (M / s)) := by ring
  have htot : 105 * s * (M / 3 + M / 5 + M / 7 + T.card * (M / s))
      ≤ 35 * s * M + 21 * s * M + 15 * s * M + 105 * T.card * M := by
    rw [hexp]
    linarith only [u1, u2, u3, u4]
  have hcomb : 105 * s * (2 * M - 4)
      ≤ 35 * s * M + 21 * s * M + 15 * s * M + 105 * T.card * M := le_trans hmult htot
  have h420 : 420 * s ≤ 4 * M := by
    have h4 := Nat.mul_le_mul_left 4 h105
    have he : 4 * (105 * s) = 420 * s := by ring
    rwa [he] at h4
  have hcombZ : ((105 * s * (2 * M - 4) : ℕ) : ℤ)
      ≤ 35 * s * M + 21 * s * M + 15 * s * M + 105 * T.card * M := by
    have h := Nat.cast_le (α := ℤ).mpr hcomb
    push_cast at h
    exact h
  have h420Z : (420 : ℤ) * s ≤ 4 * M := by
    have h := Nat.cast_le (α := ℤ).mpr h420
    push_cast at h
    exact h
  have hLz : ((105 * s * (2 * M - 4) : ℕ) : ℤ) = (210 : ℤ) * s * M - 420 * s := by
    have h4le : 4 ≤ 2 * M := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h4le]
    push_cast
    ring
  have hcombZ' : (210 : ℤ) * s * M - 420 * s
      ≤ 35 * s * M + 21 * s * M + 15 * s * M + 105 * T.card * M := by
    have h := hcombZ
    rw [hLz] at h
    exact h
  have hkey : (139 : ℤ) * s * M ≤ 105 * T.card * M + 4 * M := by
    have e71 : (35 : ℤ) * s * M + 21 * s * M + 15 * s * M = 71 * s * M := by ring
    nlinarith only [hcombZ', h420Z, e71]
  have hTcZ : (T.card : ℤ) = (M.primeFactors.card : ℤ) - 3 := by
    have h3 : 3 ≤ M.primeFactors.card := by omega
    rw [hTcard]
    rw [Nat.cast_sub h3]
    norm_num
  have hc3 : ((M.primeFactors.card - 3 : ℕ) : ℤ) = (M.primeFactors.card : ℤ) - 3 := by
    have h3 : 3 ≤ M.primeFactors.card := by omega
    rw [Nat.cast_sub h3]
    norm_num
  have hkeyZ : (139 : ℤ) * s * M ≤ (105 * ((M.primeFactors.card - 3 : ℕ) : ℤ) + 4) * M := by
    have h := hkey
    rw [hTcZ] at h
    rw [hc3]
    nlinarith only [h]
  have hkeyN : ((139 * s * M : ℕ) : ℤ) ≤ (((105 * (M.primeFactors.card - 3) + 4) * M : ℕ) : ℤ) := by
    push_cast
    exact hkeyZ
  have hkeyN' : 139 * s * M ≤ (105 * (M.primeFactors.card - 3) + 4) * M :=
    Nat.cast_le.mp hkeyN
  exact Nat.le_of_mul_le_mul_right hkeyN' (by omega : 0 < M)
