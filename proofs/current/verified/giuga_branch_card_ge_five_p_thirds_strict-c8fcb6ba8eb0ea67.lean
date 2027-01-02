-- simp.AI include begin: giuga_branch_card_ge_five_p_thirds sha256=448bfa5b3cd5252dfd912f3567b8c52bcd46f7838c597556ee2845f458b331ca
-- second-prime cardinality bound via the cofactor defect equation

-- simp.AI include begin: cycle_side_deriv_identity sha256=ab56d04aff2e2320c434aeecb366359e50317a04b74962727d40984407263cc2
theorem cycle_side_deriv_identity (M N p : ℕ)
    (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hp : p ∈ M.primeFactors)
    (hMN : (∑ t ∈ M.primeFactors, M / t) = N) :
    (M / p).primeFactors = M.primeFactors.erase p ∧
    N = M / p + p * (∑ t ∈ (M / p).primeFactors, (M / p) / t) := by
  obtain ⟨hpprime, hpdvd, hMne⟩ := Nat.mem_primeFactors.mp hp
  have hpK : p * (M / p) = M := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hpdvd]
  have hKpos : M / p ≠ 0 := by
    intro h0
    have hzero : M = 0 := by rw [← hpK, h0, mul_zero]
    omega
  have hpndvd : ¬ p ∣ M / p := by
    intro h
    obtain ⟨k, hk⟩ := h
    have hsq : p * p ∣ M := ⟨k, by rw [← hpK, hk]; ring⟩
    exact hpprime.ne_one (Nat.isUnit_iff.mp (hsqM p hsq))
  have hmem1 : ∀ t ∈ (M / p).primeFactors, t ∈ M.primeFactors.erase p := by
    intro t ht
    obtain ⟨htp, htdvdK, -⟩ := Nat.mem_primeFactors.mp ht
    have hKdiv := htdvdK
    obtain ⟨k, hk⟩ := htdvdK
    have htdvdM : t ∣ M := ⟨p * k, by rw [← hpK, hk]; ring⟩
    have htne : t ≠ p := by
      intro h
      subst h
      exact hpndvd hKdiv
    exact Finset.mem_erase.mpr ⟨htne, Nat.mem_primeFactors.mpr ⟨htp, htdvdM, hMne⟩⟩
  have hmem2 : ∀ t ∈ M.primeFactors.erase p, t ∈ (M / p).primeFactors := by
    intro t ht
    obtain ⟨htne, htmem⟩ := Finset.mem_erase.mp ht
    obtain ⟨htp, htdvdM, -⟩ := Nat.mem_primeFactors.mp htmem
    have htndvdp : ¬ t ∣ p := by
      intro h
      rcases hpprime.eq_one_or_self_of_dvd t h with h1 | h1
      · exact htp.ne_one h1
      · exact htne h1
    have htdvdK : t ∣ M / p := by
      have h2 : t ∣ p * (M / p) := by rw [hpK]; exact htdvdM
      rcases (Nat.Prime.dvd_mul htp).mp h2 with h3 | h3
      · exact absurd h3 htndvdp
      · exact h3
    exact Nat.mem_primeFactors.mpr ⟨htp, htdvdK, hKpos⟩
  have hset : (M / p).primeFactors = M.primeFactors.erase p := by
    ext t
    exact ⟨hmem1 t, hmem2 t⟩
  have hterm : ∀ t ∈ M.primeFactors.erase p, M / t = p * ((M / p) / t) := by
    intro t ht
    obtain ⟨htne, htmem⟩ := Finset.mem_erase.mp ht
    obtain ⟨htp, htdvdM, -⟩ := Nat.mem_primeFactors.mp htmem
    have htndvdp : ¬ t ∣ p := by
      intro h
      rcases hpprime.eq_one_or_self_of_dvd t h with h1 | h1
      · exact htp.ne_one h1
      · exact htne h1
    have htdvdK : t ∣ M / p := by
      have h2 : t ∣ p * (M / p) := by rw [hpK]; exact htdvdM
      rcases (Nat.Prime.dvd_mul htp).mp h2 with h3 | h3
      · exact absurd h3 htndvdp
      · exact h3
    have hKdivT := htdvdK
    obtain ⟨k, hk⟩ := htdvdK
    have hMk : M = t * (p * k) := by rw [← hpK, hk]; ring
    have h1 : t * (M / t) = M := by rw [Nat.mul_comm, Nat.div_mul_cancel htdvdM]
    have hMt : M / t = p * k :=
      Nat.mul_left_cancel htp.pos (by rw [h1]; exact hMk)
    have h1' : t * ((M / p) / t) = M / p := by
      rw [Nat.mul_comm, Nat.div_mul_cancel hKdivT]
    have hKt : (M / p) / t = k :=
      Nat.mul_left_cancel htp.pos (by rw [h1']; exact hk)
    rw [hMt, hKt]
  have hsplit : (∑ t ∈ M.primeFactors, M / t)
      = M / p + ∑ t ∈ M.primeFactors.erase p, M / t := by
    rw [← Finset.add_sum_erase M.primeFactors (fun t => M / t) hp]
  have hsum : ∑ t ∈ M.primeFactors.erase p, M / t
      = p * ∑ t ∈ (M / p).primeFactors, (M / p) / t := by
    rw [hset, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t ht => hterm t ht)
  constructor
  · exact hset
  · calc N = (∑ t ∈ M.primeFactors, M / t) := hMN.symm
      _ = M / p + ∑ t ∈ M.primeFactors.erase p, M / t := hsplit
      _ = M / p + p * ∑ t ∈ (M / p).primeFactors, (M / p) / t := by rw [hsum]
-- simp.AI include end: cycle_side_deriv_identity

-- simp.AI include begin: giuga_branch_cofactor_defect sha256=730479e7ef9390e6ee857500c27567e0ea177d1bd3e724d981b959cb685e6cb6
-- simp.AI include begin: giuga_sum_div_mul_prime sha256=7f3fc6838f67738d4848f237e92f0eee56f2fa6984395f1defc35c165b0dfcb0
theorem giuga_sum_div_mul_prime (m q : ℕ) (hq : Nat.Prime q) (hcop : Nat.Coprime m q) :
    (∑ p ∈ (m * q).primeFactors, (m * q) / p) = m + q * (∑ p ∈ m.primeFactors, m / p) := by
  have hndvd : ¬ q ∣ m := by
    intro hd
    have h2 : q ∣ 1 := by
      have hg : q ∣ Nat.gcd m q := Nat.dvd_gcd hd (dvd_refl q)
      rw [hcop] at hg
      exact hg
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have hmne : m ≠ 0 := by
    intro hm0
    exact hndvd (hm0 ▸ dvd_zero q)
  have hqne : q ≠ 0 := hq.ne_zero
  have hqnot : q ∉ m.primeFactors := by
    intro hmem
    have hd : q ∣ m := by
      have h := Nat.mem_primeFactors.mp hmem
      tauto
    exact hndvd hd
  have hpf : (m * q).primeFactors = m.primeFactors ∪ {q} := by
    rw [Nat.primeFactors_mul hmne hqne, Nat.Prime.primeFactors hq]
  rw [hpf, Finset.sum_union (Finset.disjoint_singleton_right.mpr hqnot), Finset.sum_singleton]
  have hsing : m * q / q = m := by
    rw [Nat.mul_comm m q]
    exact Nat.mul_div_right m hq.pos
  have hkey : ∑ p ∈ m.primeFactors, m * q / p = q * ∑ p ∈ m.primeFactors, m / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpd : p ∣ m := by
      have h := Nat.mem_primeFactors.mp hp
      tauto
    calc m * q / p = q * m / p := by rw [Nat.mul_comm m q]
      _ = q * (m / p) := Nat.mul_div_assoc q hpd
  rw [hsing, hkey]
  ring
-- simp.AI include end: giuga_sum_div_mul_prime

theorem giuga_branch_cofactor_defect (m q : ℕ) (hq : Nat.Prime q) (hcop : Nat.Coprime m q)
    (hm : 1 ≤ m)
    (h : (∑ p ∈ (m * q).primeFactors, (m * q) / p) = 2 * (m * q) - 4) :
    q * (2 * m - (∑ p ∈ m.primeFactors, m / p)) = m + 4 := by
  have hs := giuga_sum_div_mul_prime m q hq hcop
  set t := ∑ p ∈ m.primeFactors, m / p with ht
  have h1 : m + q * (∑ p ∈ m.primeFactors, m / p) = 2 * (m * q) - 4 := by
    rw [← hs]
    exact h
  have h1t : m + q * t = 2 * (m * q) - 4 := by
    rw [ht]
    exact h1
  have hbig : 4 ≤ 2 * (m * q) := by
    have h3 : 1 * 2 ≤ m * q := Nat.mul_le_mul hm hq.two_le
    have h2 : 2 ≤ m * q := by simpa using h3
    omega
  have hZ : (m : ℤ) + (q : ℤ) * (t : ℤ) = 2 * ((m : ℤ) * (q : ℤ)) - 4 := by
    have hc : ((m + q * t : ℕ) : ℤ) = ((2 * (m * q) - 4 : ℕ) : ℤ) := by rw [h1t]
    rw [Nat.cast_sub hbig] at hc
    push_cast at hc
    linarith
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  have hAsmallZ : (t : ℤ) ≤ 2 * (m : ℤ) := by nlinarith [hZ, hqpos]
  have hAsmall : t ≤ 2 * m := by exact_mod_cast hAsmallZ
  have hsubZ : ((2 * m - t : ℕ) : ℤ) = 2 * (m : ℤ) - (t : ℤ) := by
    rw [Nat.cast_sub hAsmall]
    push_cast
    ring
  have hfinalZ : ((q * (2 * m - t) : ℕ) : ℤ) = ((m + 4 : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hsubZ, Nat.cast_add, Nat.cast_ofNat]
    nlinarith [hZ]
  exact Nat.cast_injective hfinalZ
-- simp.AI include end: giuga_branch_cofactor_defect
theorem giuga_branch_card_ge_five_p_thirds (M r p : ℕ)
    (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors) (hpr : p ≠ r)
    (hleast : ∀ q ∈ M.primeFactors, r ≤ q)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q)
    (hk : 3 ≤ M.primeFactors.card) :
    5 * p ≤ 3 * M.primeFactors.card := by
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hrne2 : r ≠ 2 := by
    intro h2
    have hd : 2 ∣ M := by rw [← h2]; exact Nat.dvd_of_mem_primeFactors hr
    have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hone : M % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hr3 : 3 ≤ r := by have := hrprime.two_le; omega
  have hple : r ≤ p := hleast p hp
  have hplt : r < p := lt_of_le_of_ne hple (Ne.symm hpr)
  have hpne2 : p ≠ 2 := by omega
  have hp4 : p ≠ 4 := by
    intro h4; rw [h4] at hpprime; norm_num at hpprime
  have hp5 : 5 ≤ p := by have := hpprime.two_le; omega
  obtain ⟨hS_eq, hN⟩ := cycle_side_deriv_identity M (2 * M - 4) r hM hsq hr hderiv
  set m := M / r with hm
  set S := m.primeFactors with hSdef
  set σ := ∑ t ∈ S, m / t with hσdef
  have hSm : S = M.primeFactors.erase r := by
    simpa [← hm, ← hSdef] using hS_eq
  have hN' : 2 * M - 4 = m + r * σ := by
    simpa [← hm, ← hSdef, ← hσdef] using hN
  have hcardS : S.card = M.primeFactors.card - 1 := by
    rw [hSm, Finset.card_erase_of_mem hr]
  have hpq : p ∈ S := by
    rw [hSm]; exact Finset.mem_erase.mpr ⟨hpr, hp⟩
  obtain ⟨hpprime', hpdvdm, hmne0⟩ := Nat.mem_primeFactors.mp hpq
  have hmp : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hmne0)
  have hmuleq : p * (m / p) = m := Nat.mul_div_cancel' hpdvdm
  have hrdvdm : ¬ r ∣ m := by
    intro hd
    have hmem : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hrprime, hd, hmne0⟩
    rw [← hSdef, hSm] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hcopmr : Nat.Coprime m r := by
    have h1 : Nat.Coprime r m := (Nat.Prime.coprime_iff_not_dvd hrprime).mpr hrdvdm
    exact h1.symm
  have h_mr : m * r = M := by
    rw [hm]; exact Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hr)
  have hcof : r * (2 * m - σ) = m + 4 := by
    have h := giuga_branch_cofactor_defect m r hrprime hcopmr hmp (by rw [h_mr]; exact hderiv)
    simpa [← hm, ← hSdef, ← hσdef] using h
  set D := (m + 4) / r with hDdef
  have hrdvd4 : r ∣ m + 4 := ⟨2 * m - σ, hcof.symm⟩
  have hDmul : r * D = m + 4 := by
    have h := Nat.div_mul_cancel hrdvd4
    rw [hDdef]
    rw [mul_comm]
    exact h
  have hDeq : 2 * m - σ = D := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < r)
    rw [hcof, hDmul]
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | hpos
    · rw [h0, mul_zero] at hDmul; omega
    · exact hpos
  have hσD : σ + D = 2 * m := by omega
  have hpσD : p * σ + p * D = 2 * p * m := by
    have h : p * (σ + D) = p * (2 * m) := by rw [hσD]
    rw [Nat.mul_add] at h
    rw [h]
    ring
  set T := S.erase p with hTdef
  set τ := ∑ t ∈ T, p * (m / t) with hτdef
  have hsplit : p * σ = m + τ := by
    have hsum : p * σ = ∑ t ∈ S, p * (m / t) := by
      rw [hσdef, Finset.mul_sum]
    have hadd := Finset.add_sum_erase S (fun t => p * (m / t)) hpq
    rw [hsum, ← hadd, hmuleq]
  -- term bound
  have hterm : ∀ t ∈ T, (p + 2) * (p * (m / t)) ≤ p * m := by
    intro t ht
    obtain ⟨htne, htS⟩ := Finset.mem_erase.mp ht
    have htM : t ∈ M.primeFactors := by
      have : t ∈ M.primeFactors.erase r := by rw [← hSm]; exact htS
      exact (Finset.mem_erase.mp this).2
    have htr : t ≠ r := by
      have : t ∈ M.primeFactors.erase r := by rw [← hSm]; exact htS
      exact (Finset.mem_erase.mp this).1
    have htprime : Nat.Prime t := Nat.prime_of_mem_primeFactors htM
    have htle : p ≤ t := hsecond t htM htr
    have htlt : p < t := lt_of_le_of_ne htle (Ne.symm htne)
    have htne2 : t ≠ 2 := by
      intro h2
      have hd : 2 ∣ M := by rw [← h2]; exact Nat.dvd_of_mem_primeFactors htM
      have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
      have hone : M % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    have htpodd : Odd t := by
      rcases htprime.eq_two_or_odd with h2 | h
      · exact absurd h2 htne2
      · exact Nat.odd_iff.mpr h
    have hpp : Odd p := by
      rcases hpprime.eq_two_or_odd with h2 | h
      · exact absurd (by omega : p = 2) hpne2
      · exact Nat.odd_iff.mpr h
    have htge : p + 2 ≤ t := by
      obtain ⟨a, ha⟩ := hpp
      obtain ⟨b, hb⟩ := htpodd
      omega
    have tdvdm : t ∣ m := Nat.dvd_of_mem_primeFactors htS
    have htm : t * (m / t) = m := Nat.mul_div_cancel' tdvdm
    calc (p + 2) * (p * (m / t)) ≤ t * (p * (m / t)) := Nat.mul_le_mul_right _ htge
      _ = p * (t * (m / t)) := by ring
      _ = p * m := by rw [htm]
  have hTcard : T.card = S.card - 1 := Finset.card_erase_of_mem hpq
  have hsumT : (p + 2) * τ ≤ (S.card - 1) * (p * m) := by
    have h1 : (p + 2) * τ = ∑ t ∈ T, (p + 2) * (p * (m / t)) := by
      rw [hτdef, Finset.mul_sum]
    rw [h1]
    calc ∑ t ∈ T, (p + 2) * (p * (m / t)) ≤ ∑ t ∈ T, p * m := Finset.sum_le_sum hterm
      _ = T.card * (p * m) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (S.card - 1) * (p * m) := by rw [hTcard]
  -- lower bound m >= p*(p+2)
  have hTnon : T.Nonempty := by
    apply Finset.card_pos.mp
    rw [hTcard]
    omega
  have hm_ge : p * (p + 2) ≤ m := by
    obtain ⟨t0, ht0T⟩ := hTnon
    obtain ⟨ht0ne, ht0S⟩ := Finset.mem_erase.mp ht0T
    have ht0M : t0 ∈ M.primeFactors := by
      have hmem : t0 ∈ M.primeFactors.erase r := by rw [← hSm]; exact ht0S
      exact (Finset.mem_erase.mp hmem).2
    have ht0r : t0 ≠ r := by
      have hmem : t0 ∈ M.primeFactors.erase r := by rw [← hSm]; exact ht0S
      exact (Finset.mem_erase.mp hmem).1
    have ht0prime : Nat.Prime t0 := Nat.prime_of_mem_primeFactors ht0M
    have ht0le : p ≤ t0 := hsecond t0 ht0M ht0r
    have ht0gt : p < t0 := lt_of_le_of_ne ht0le (Ne.symm ht0ne)
    have ht0ne2 : t0 ≠ 2 := by
      intro h2
      have hd : 2 ∣ M := by rw [← h2]; exact Nat.dvd_of_mem_primeFactors ht0M
      have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
      have hone : M % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    have ht0odd : Odd t0 := by
      rcases ht0prime.eq_two_or_odd with h2 | h
      · exact absurd h2 ht0ne2
      · exact Nat.odd_iff.mpr h
    have hpp : Odd p := by
      rcases hpprime.eq_two_or_odd with h2 | h
      · exact absurd (by omega : p = 2) hpne2
      · exact Nat.odd_iff.mpr h
    have ht0ge : p + 2 ≤ t0 := by
      obtain ⟨a, ha⟩ := hpp
      obtain ⟨b, hb⟩ := ht0odd
      omega
    have ht0dvdm : t0 ∣ m := Nat.dvd_of_mem_primeFactors ht0S
    have hcop : Nat.Coprime t0 p := (Nat.coprime_primes ht0prime hpprime).mpr ht0ne
    have hdvd : t0 ∣ p * (m / p) := by
      rw [hmuleq]; exact ht0dvdm
    have ht0dvdmp : t0 ∣ m / p := hcop.dvd_of_dvd_mul_left hdvd
    have hmpne : m / p ≠ 0 := by
      intro h0
      rw [h0, Nat.mul_zero] at hmuleq
      omega
    have ht0lemp : t0 ≤ m / p := Nat.le_of_dvd (Nat.pos_of_ne_zero hmpne) ht0dvdmp
    have h1 : p * t0 ≤ p * (m / p) := Nat.mul_le_mul_left p ht0lemp
    have h2 : p * (p + 2) ≤ p * t0 := Nat.mul_le_mul_left p ht0ge
    omega
  -- final rational assembly
  have hcardeq : M.primeFactors.card = S.card + 1 := by omega
  rw [hcardeq]
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hmQpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hAQ : (p : ℚ) * (σ : ℚ) + (p : ℚ) * (D : ℚ) = 2 * (p : ℚ) * (m : ℚ) := by
    exact_mod_cast hpσD
  have hBQ : (p : ℚ) * (σ : ℚ) = (m : ℚ) + (τ : ℚ) := by exact_mod_cast hsplit
  have hCQ : ((p : ℚ) + 2) * (τ : ℚ) ≤ ((S.card : ℚ) - 1) * ((p : ℚ) * (m : ℚ)) := by
    have hC1 : ((S.card - 1 : ℕ) : ℚ) = (S.card : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ S.card)]; norm_num
    have hcast : (((p + 2) * τ : ℕ) : ℚ) ≤ (((S.card - 1) * (p * m) : ℕ) : ℚ) := by
      exact_mod_cast hsumT
    push_cast at hcast
    rw [hC1] at hcast
    exact hcast
  have h3D : 3 * (D : ℚ) ≤ (m : ℚ) + 4 := by
    have hnat : 3 * D ≤ m + 4 := by
      rw [← hDmul]
      exact Nat.mul_le_mul_right D hr3
    exact_mod_cast hnat
  have hE : (p : ℚ) * ((p : ℚ) + 2) ≤ (m : ℚ) := by exact_mod_cast hm_ge
  have hp5Q : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
  have hτlow : (τ : ℚ) ≥ 2 * (p : ℚ) * (m : ℚ) - (m : ℚ) - (p : ℚ) * ((m : ℚ) + 4) / 3 := by
    nlinarith [hAQ, hBQ, h3D, hpQ]
  have hCQ' : ((S.card : ℚ) - 1) * ((p : ℚ) * (m : ℚ)) ≥ ((p : ℚ) + 2) * (τ : ℚ) := by linarith [hCQ]
  have hstep : 3 * (((S.card : ℚ) - 1) * ((p : ℚ) * (m : ℚ))) ≥
      ((p : ℚ) + 2) * ((m : ℚ) * (5 * (p : ℚ) - 3) - 4 * (p : ℚ)) := by
    nlinarith [hτlow, hCQ', hpQ]
  have hstep2 : ((p : ℚ) + 2) * ((m : ℚ) * (5 * (p : ℚ) - 3) - 4 * (p : ℚ)) ≥
      (m : ℚ) * ((5 * (p : ℚ) * (p : ℚ) + 7 * (p : ℚ) - 10)) := by
    nlinarith [hE, hpQ]
  have hstep3 : 3 * (((S.card : ℚ) - 1) * ((p : ℚ) * (m : ℚ))) ≥
      (m : ℚ) * (5 * (p : ℚ) * (p : ℚ) + 7 * (p : ℚ) - 10) := by linarith [hstep, hstep2]
  have hstep4 : 3 * ((S.card : ℚ) - 1) * (p : ℚ) ≥ 5 * (p : ℚ) * (p : ℚ) + 7 * (p : ℚ) - 10 := by
    have hmpos : (0 : ℚ) < (m : ℚ) := hmQpos
    nlinarith [hstep3, hmQpos]
  have hstep5 : 3 * ((S.card : ℚ) - 1) ≥ 5 * ((p : ℚ) + 1) := by
    have h1 : (5 : ℚ) * (p : ℚ) * (p : ℚ) + 7 * (p : ℚ) - 10 ≥ 5 * (p : ℚ) * ((p : ℚ) + 1) := by
      nlinarith [hp5Q]
    have h2 : 3 * ((S.card : ℚ) - 1) * (p : ℚ) ≥ 5 * (p : ℚ) * ((p : ℚ) + 1) := by linarith [hstep4, h1]
    have hpQ0 : (0 : ℚ) < (p : ℚ) := hpQ
    nlinarith [h2, hpQ]
  have hQgoal : 5 * (p : ℚ) ≤ 3 * ((S.card : ℚ) + 1) := by linarith [hstep5]
  exact_mod_cast hQgoal
-- simp.AI include end: giuga_branch_card_ge_five_p_thirds

-- simp.AI include begin: giuga_branch_card_even sha256=aef757b4afd2316c3b9e33be9bb3cd58fde9de39a6741ad4b804fb318fd05d1c
private lemma sum_mod_two_map_aux (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ x ∈ s, f x % 2 = 1) :
    (∑ x ∈ s, f x) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : f a % 2 = 1 := h a (Finset.mem_insert_self a s)
      have hs : ∀ x ∈ s, f x % 2 = 1 := fun x hx => h x (Finset.mem_insert_of_mem hx)
      have h2 : (∑ x ∈ s, f x) % 2 = s.card % 2 := ih hs
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      omega

theorem giuga_branch_card_even (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    Even M.primeFactors.card := by
  have hterm : ∀ p ∈ M.primeFactors, (fun q : ℕ => M / q) p % 2 = 1 := by
    intro p hp
    rw [← Nat.odd_iff]
    exact Odd.of_dvd_nat hodd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
  have haux := sum_mod_two_map_aux M.primeFactors (fun q : ℕ => M / q) hterm
  have hrhs : (2 * M - 4) % 2 = 0 := by
    have h2 : 2 * M - 4 = 2 * (M - 2) := by omega
    rw [h2, Nat.mul_mod_right]
  rw [Nat.even_iff]
  have key := haux
  rw [h, hrhs] at key
  exact key.symm
-- simp.AI include end: giuga_branch_card_even

theorem giuga_branch_card_ge_five_p_thirds_strict (M r p : ℕ)
    (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors) (hpr : p ≠ r)
    (hleast : ∀ q ∈ M.primeFactors, r ≤ q)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q)
    (hk : 3 ≤ M.primeFactors.card) :
    5 * p + 1 ≤ 3 * M.primeFactors.card := by
  have hge := giuga_branch_card_ge_five_p_thirds M r p hM hodd hsq hderiv hr hp hpr hleast hsecond hk
  have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpdvd
    have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hpdvd
    have hoddmod : M % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hpodd : Odd p := (Nat.mem_primeFactors.mp hp).1.odd_of_ne_two hp2
  have h5podd : Odd (5 * p) := (by decide : Odd 5).mul hpodd
  have heven : Even M.primeFactors.card := giuga_branch_card_even M hM hodd hsq hderiv
  have hne : 5 * p ≠ 3 * M.primeFactors.card := by
    intro heq
    obtain ⟨t, ht⟩ := h5podd
    obtain ⟨s, hs⟩ := heven.mul_left 3
    rw [heq] at ht
    omega
  omega
