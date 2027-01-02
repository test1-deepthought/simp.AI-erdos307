import Mathlib

-- simp.AI include begin: giuga_branch_defect_shift_sixteen sha256=a28b16fbd0314249d051aba61b098bd47cc82ae3a844894e12392add763b183b
-- simp.AI include begin: giuga_branch_defect_shift_eight sha256=f3153eaee7eb7d09129af6e8c3cea07ef627b5b068f0157e79f6cbad9017d9fe
-- giuga_branch_defect_shift_eight

-- simp.AI include begin: giuga_profile_antitone sha256=440e7ec4d07a75b315ca0a5b9377589d41f7b4bf123b5f595001deb658e70213
-- giuga_profile_antitone : strict antitonicity of the defect profile t_p = (M/p+4)/p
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

theorem giuga_profile_antitone (M p q : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) (hq : q ∈ M.primeFactors) (hpq : p < q) :
    (M / q + 4) / q < (M / p + 4) / p := by
  have hpdiv : p ∣ (M / p + 4) :=
    giuga_prime_dvd_cofactor_add_four M hsq hM hderiv p hp
  have hqdiv : q ∣ (M / q + 4) :=
    giuga_prime_dvd_cofactor_add_four M hsq hM hderiv q hq
  have hptp : p * ((M / p + 4) / p) = M / p + 4 := by
    rw [mul_comm]; exact Nat.div_mul_cancel hpdiv
  have hqtq : q * ((M / q + 4) / q) = M / q + 4 := by
    rw [mul_comm]; exact Nat.div_mul_cancel hqdiv
  have hp2 : 0 < p :=
    lt_of_lt_of_le (by norm_num) (Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp))
  have hle : M / q + 4 ≤ M / p + 4 :=
    Nat.add_le_add_right (Nat.div_le_div_left hpq.le hp2) 4
  have htqpos : 0 < (M / q + 4) / q := by
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    rw [h0, mul_zero] at hqtq
    exact absurd hqtq.symm (Nat.succ_ne_zero (M / q + 3))
  have hA : (p + 1) * ((M / q + 4) / q) ≤ q * ((M / q + 4) / q) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpq)
  have hB : q * ((M / q + 4) / q) ≤ p * ((M / p + 4) / p) := by
    rw [hqtq, hptp]; exact hle
  have hchain : (p + 1) * ((M / q + 4) / q) ≤ p * ((M / p + 4) / p) :=
    le_trans hA hB
  have hexp : (p + 1) * ((M / q + 4) / q) =
      p * ((M / q + 4) / q) + (M / q + 4) / q := by ring
  rw [hexp] at hchain
  exact Nat.lt_of_mul_lt_mul_left
    (lt_of_lt_of_le (Nat.lt_add_of_pos_right htqpos) hchain)
-- simp.AI include end: giuga_profile_antitone

-- simp.AI include begin: giuga_branch_defect_cofactor_mod_eight sha256=fad11febc42a46e5f677ba866778000c471015b54d1009d4ae165f53033e53eb
-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
theorem giuga_branch_defect_cofactor_mod_eight (M p : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (hp : p ∈ M.primeFactors) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : ((M / p + 4) / p) % 8 = (M + 4) % 8 := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hMxp : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
  have hp_not_two : p ≠ 2 := by
    intro hp2
    subst p
    obtain ⟨c, hc⟩ := hp_dvd
    rcases hodd with ⟨k, hk⟩
    omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_not_two
  have hcoef : p ∣ (M / p + 4) := giuga_prime_dvd_cofactor_plus_four M p hM hsq hp h
  have hpc : p * ((M / p + 4) / p) = M / p + 4 := Nat.mul_div_cancel' hcoef
  have hp2mod : p ^ 2 % 8 = 1 := by
    obtain ⟨t, ht⟩ := Nat.eight_dvd_sq_sub_one_of_odd hp_odd
    have hppos : 0 < p := by have := hp_prime.two_le; omega
    have hp2ge : 1 ≤ p ^ 2 := Nat.succ_le_of_lt (pow_pos hppos 2)
    have hp2eq : p ^ 2 = 8 * t + 1 := by
      have hsub := Nat.sub_add_cancel hp2ge
      rw [ht] at hsub
      exact hsub.symm
    rw [hp2eq]
    omega
  let t := (M / p + 4) / p
  have hmul : p ^ 2 * t = M + 4 * p := by
    calc
      p ^ 2 * t = p * (p * t) := by ring
      _ = p * (M / p + 4) := by rw [hpc]
      _ = p * (M / p) + 4 * p := by ring
      _ = M + 4 * p := by rw [hMxp]
  have hleft : (p ^ 2 * t) % 8 = t % 8 := by
    rw [Nat.mul_mod, hp2mod, one_mul, Nat.mod_mod]
  have h4p : (4 * p) % 8 = 4 := by
    obtain ⟨k, hk⟩ := hp_odd
    rw [hk]
    omega
  have hright : (M + 4 * p) % 8 = (M + 4) % 8 := by
    calc
      (M + 4 * p) % 8 = (M % 8 + (4 * p) % 8) % 8 := Nat.add_mod _ _ _
      _ = (M % 8 + 4) % 8 := by rw [h4p]
      _ = (M + 4) % 8 := by simpa using (Nat.add_mod M 4 8).symm
  have hmeq : (p ^ 2 * t) % 8 = (M + 4 * p) % 8 := by rw [hmul]
  calc
    t % 8 = (p ^ 2 * t) % 8 := hleft.symm
    _ = (M + 4 * p) % 8 := hmeq
    _ = (M + 4) % 8 := hright
-- simp.AI include end: giuga_branch_defect_cofactor_mod_eight

theorem giuga_branch_defect_shift_eight (M p q : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) (hq : q ∈ M.primeFactors) (hpq : p < q) :
    (M / q + 4) / q + 8 ≤ (M / p + 4) / p := by
  have hmodp : ((M / p + 4) / p) % 8 = (M + 4) % 8 :=
    giuga_branch_defect_cofactor_mod_eight M p hM hodd hsq hp h
  have hmodq : ((M / q + 4) / q) % 8 = (M + 4) % 8 :=
    giuga_branch_defect_cofactor_mod_eight M q hM hodd hsq hq h
  have hmod : ((M / q + 4) / q) % 8 = ((M / p + 4) / p) % 8 := by
    rw [hmodq, hmodp]
  have hlt : (M / q + 4) / q < (M / p + 4) / p :=
    giuga_profile_antitone M p q hM hsq h hp hq hpq
  omega
-- simp.AI include end: giuga_branch_defect_shift_eight

-- simp.AI include begin: giuga_branch_defect_cofactor_mod_sixteen sha256=40bb944eb6f1d3303b05533efc78cdb95d9499b686ebcf6dceefa1487206d7b9
-- marker

-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
theorem giuga_branch_cofactor_quotient_odd
    (M p : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) :
    Odd ((M / p + 4) / p) := by
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hdiv : p ∣ (M / p + 4) := giuga_prime_dvd_cofactor_plus_four M p hM hsq hp h
  have hpne2 : p ≠ 2 := by
    intro h2
    subst h2
    exact (Odd.not_two_dvd_nat hodd) hpdvd
  have hMp : Odd (M / p) := by
    have hmul : p * (M / p) = M := Nat.mul_div_cancel' hpdvd
    have hodd' : Odd (p * (M / p)) := by rw [hmul]; exact hodd
    exact (Nat.odd_mul.mp hodd').2
  have hadd : Odd (M / p + 4) := by
    obtain ⟨a, ha⟩ := hMp
    exact ⟨a + 2, by omega⟩
  have hmul2 : p * ((M / p + 4) / p) = M / p + 4 := Nat.mul_div_cancel' hdiv
  have hprod : Odd (p * ((M / p + 4) / p)) := by rw [hmul2]; exact hadd
  exact (Nat.odd_mul.mp hprod).2
-- simp.AI include end: giuga_branch_cofactor_quotient_odd

-- simp.AI include begin: odd_sq_mod_sixteen_class sha256=5b78d2ec5d4354d448e307722ec5cbadad4536c5df6f523d1c114ebda44dc725
lemma odd_sq_mod_sixteen_class (n : ℕ) (hn : Odd n) :
    n ^ 2 % 16 = if n % 8 = 3 ∨ n % 8 = 5 then 9 else 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hk : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  have hdiv := Nat.div_add_mod k 4
  interval_cases h : k % 4
  · have hkq : k = 4 * (k / 4) := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4)) + 1) % 8 = 1 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 1 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 1) + 1) % 8 = 3 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 2 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 2) + 1) % 8 = 5 := by omega
    simp [hmod]
    ring_nf
    omega
  · have hkq : k = 4 * (k / 4) + 3 := by omega
    rw [hkq]
    have hmod : (2 * (4 * (k / 4) + 3) + 1) % 8 = 7 := by omega
    simp [hmod]
    ring_nf
    omega
-- simp.AI include end: odd_sq_mod_sixteen_class

theorem giuga_branch_defect_cofactor_mod_sixteen
    (M p : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) :
    ((M / p + 4) / p) % 16 =
      if p % 8 = 3 ∨ p % 8 = 5 then (M + 4 * p + 8) % 16
      else (M + 4 * p) % 16 := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hp_not_two : p ≠ 2 := by
    intro hp2
    subst p
    obtain ⟨c, hc⟩ := hp_dvd
    rcases hodd with ⟨k, hk⟩
    omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_not_two
  have hcoef : p ∣ (M / p + 4) := giuga_prime_dvd_cofactor_plus_four M p hM hsq hp h
  have hMxp : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
  let t := (M / p + 4) / p
  have hpc : p * t = M / p + 4 := Nat.mul_div_cancel' hcoef
  have hmul : p ^ 2 * t = M + 4 * p := by
    calc
      p ^ 2 * t = p * (p * t) := by ring
      _ = p * (M / p + 4) := by rw [hpc]
      _ = p * (M / p) + 4 * p := by ring
      _ = M + 4 * p := by rw [hMxp]
  have ht_odd : Odd t := giuga_branch_cofactor_quotient_odd M p hM hodd hsq h hp
  have hsqclass : p ^ 2 % 16 = if p % 8 = 3 ∨ p % 8 = 5 then 9 else 1 :=
    odd_sq_mod_sixteen_class p hp_odd
  by_cases hclass : p % 8 = 3 ∨ p % 8 = 5
  · have hp2 : p ^ 2 % 16 = 9 := by simpa [hclass] using hsqclass
    have hmod2 : Nat.ModEq 16 (p ^ 2 * t) (9 * t) := by
      rw [Nat.ModEq]
      simp [Nat.mul_mod, hp2]
    have hmod3 : Nat.ModEq 16 (9 * t) (t + 8) := by
      rw [Nat.ModEq]
      obtain ⟨k, hk⟩ := ht_odd
      rw [hk]
      omega
    have hmod : Nat.ModEq 16 (M + 4 * p) (t + 8) := by
      rw [← hmul]
      exact hmod2.trans hmod3
    have hmodadd : Nat.ModEq 16 (M + 4 * p + 8) (t + 16) := hmod.add_right 8
    have hfinal : Nat.ModEq 16 (M + 4 * p + 8) t := by
      simpa using hmodadd
    rw [if_pos hclass]
    exact hfinal.symm
  · have hp2 : p ^ 2 % 16 = 1 := by simpa [hclass] using hsqclass
    have hmod2 : Nat.ModEq 16 (p ^ 2 * t) t := by
      rw [Nat.ModEq]
      simp [Nat.mul_mod, hp2]
    have hmod : Nat.ModEq 16 (M + 4 * p) t := by
      rw [← hmul]
      exact hmod2
    rw [if_neg hclass]
    exact hmod.symm
-- simp.AI include end: giuga_branch_defect_cofactor_mod_sixteen
theorem giuga_branch_defect_shift_sixteen (M p q : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) (hq : q ∈ M.primeFactors) (hpq : p < q)
    (hclass : (p % 8 = 1 ∨ p % 8 = 3) ↔ (q % 8 = 1 ∨ q % 8 = 3)) :
    (M / q + 4) / q + 16 ≤ (M / p + 4) / p := by
  set kp : ℕ := (M / p + 4) / p with hkpdef
  set kq : ℕ := (M / q + 4) / q with hkqdef
  have h8 : kq + 8 ≤ kp := by
    have hh := giuga_branch_defect_shift_eight M p q hM hodd hsq h hp hq hpq
    simpa [kp, kq] using hh
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hqdvd : q ∣ M := Nat.dvd_of_mem_primeFactors hq
  have hp_ne_two : p ≠ 2 := by
    intro h2
    subst p
    exact (Odd.not_two_dvd_nat hodd) hpdvd
  have hq_ne_two : q ≠ 2 := by
    intro h2
    subst q
    exact (Odd.not_two_dvd_nat hodd) hqdvd
  have hp_odd : Odd p := hpprime.odd_of_ne_two hp_ne_two
  have hq_odd : Odd q := hqprime.odd_of_ne_two hq_ne_two
  have hpdec8 : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  have hqdec8 : q = 8 * (q / 8) + q % 8 := (Nat.div_add_mod q 8).symm
  have hpdec2 : p = 2 * (p / 2) + p % 2 := (Nat.div_add_mod p 2).symm
  have hqdec2 : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
  have hp_par : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hq_par : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  have hp8val : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have hlt : p % 8 < 8 := Nat.mod_lt p (by norm_num)
    omega
  have hq8val : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by
    have hlt : q % 8 < 8 := Nat.mod_lt q (by norm_num)
    omega
  have h4p : (4 * p) % 16 = (4 * (p % 8)) % 16 := by
    conv_lhs => rw [hpdec8]
    have h32 : (32 * (p / 8)) % 16 = 0 := by
      rw [Nat.mul_mod]
      norm_num
    calc
      (4 * (8 * (p / 8) + p % 8)) % 16
          = (32 * (p / 8) + 4 * (p % 8)) % 16 := by ring_nf
      _ = ((32 * (p / 8)) % 16 + (4 * (p % 8)) % 16) % 16 := by rw [Nat.add_mod]
      _ = (0 + (4 * (p % 8)) % 16) % 16 := by rw [h32]
      _ = (4 * (p % 8)) % 16 := by rw [Nat.zero_add, Nat.mod_mod]
  have h4q : (4 * q) % 16 = (4 * (q % 8)) % 16 := by
    conv_lhs => rw [hqdec8]
    have h32 : (32 * (q / 8)) % 16 = 0 := by
      rw [Nat.mul_mod]
      norm_num
    calc
      (4 * (8 * (q / 8) + q % 8)) % 16
          = (32 * (q / 8) + 4 * (q % 8)) % 16 := by ring_nf
      _ = ((32 * (q / 8)) % 16 + (4 * (q % 8)) % 16) % 16 := by rw [Nat.add_mod]
      _ = (0 + (4 * (q % 8)) % 16) % 16 := by rw [h32]
      _ = (4 * (q % 8)) % 16 := by rw [Nat.zero_add, Nat.mod_mod]
  have hkpmod : kp % 16 =
      (if p % 8 = 3 ∨ p % 8 = 5 then (M + 4 * p + 8) % 16 else (M + 4 * p) % 16) := by
    simpa [kp] using giuga_branch_defect_cofactor_mod_sixteen M p hM hodd hsq h hp
  have hkqmod : kq % 16 =
      (if q % 8 = 3 ∨ q % 8 = 5 then (M + 4 * q + 8) % 16 else (M + 4 * q) % 16) := by
    simpa [kq] using giuga_branch_defect_cofactor_mod_sixteen M q hM hodd hsq h hq
  have hM4 : (M + 4) % 16 = (M % 16 + 4) % 16 := by
    rw [Nat.add_mod]
  have hM12 : (M + 12) % 16 = (M % 16 + 12) % 16 := by
    rw [Nat.add_mod]
  have hmodcases : ∀ r : ℕ, r < 16 →
      (((r + 12) % 16 + 8) % 16 = (r + 4) % 16) ∧
      (((r + 4) % 16 + 8) % 16 = (r + 12) % 16) := by
    intro r hr
    interval_cases r <;> norm_num
  have hMr : M % 16 < 16 := Nat.mod_lt M (by norm_num)
  have hres_p : kp % 16 =
      (if (p % 8 = 1 ∨ p % 8 = 3) then (M + 4) % 16 else (M + 12) % 16) := by
    rcases hp8val with h1 | h3 | h5 | h7
    · have hkp : kp % 16 = (M + 4 * p) % 16 := by simpa [h1] using hkpmod
      have hp4 : (4 * p) % 16 = 4 := by simpa [h1] using h4p
      have hcalc : (M + 4 * p) % 16 = (M + 4) % 16 := by
        calc
          (M + 4 * p) % 16 = (M % 16 + (4 * p) % 16) % 16 := by rw [Nat.add_mod]
          _ = (M % 16 + 4) % 16 := by rw [hp4]
          _ = (M + 4) % 16 := hM4.symm
      have hh := hkp.trans hcalc
      simpa [h1] using hh
    · have hkp : kp % 16 = (M + 4 * p + 8) % 16 := by simpa [h3] using hkpmod
      have hp4 : (4 * p) % 16 = 12 := by simpa [h3] using h4p
      have hcalc : (M + 4 * p + 8) % 16 = (M + 4) % 16 := by
        have hM4p : (M + 4 * p) % 16 = (M % 16 + (4 * p) % 16) % 16 := by rw [Nat.add_mod]
        calc
          (M + 4 * p + 8) % 16 = ((M + 4 * p) % 16 + 8 % 16) % 16 := by rw [Nat.add_mod]
          _ = ((M + 4 * p) % 16 + 8) % 16 := by norm_num
          _ = (((M % 16 + (4 * p) % 16) % 16) + 8) % 16 := by rw [hM4p]
          _ = (((M % 16 + 12) % 16) + 8) % 16 := by rw [hp4]
          _ = (M % 16 + 4) % 16 := (hmodcases (M % 16) hMr).1
          _ = (M + 4) % 16 := hM4.symm
      have hh := hkp.trans hcalc
      simpa [h3] using hh
    · have hkp : kp % 16 = (M + 4 * p + 8) % 16 := by simpa [h5] using hkpmod
      have hp4 : (4 * p) % 16 = 4 := by simpa [h5] using h4p
      have hcalc : (M + 4 * p + 8) % 16 = (M + 12) % 16 := by
        have hM4p : (M + 4 * p) % 16 = (M % 16 + (4 * p) % 16) % 16 := by rw [Nat.add_mod]
        calc
          (M + 4 * p + 8) % 16 = ((M + 4 * p) % 16 + 8 % 16) % 16 := by rw [Nat.add_mod]
          _ = ((M + 4 * p) % 16 + 8) % 16 := by norm_num
          _ = (((M % 16 + (4 * p) % 16) % 16) + 8) % 16 := by rw [hM4p]
          _ = (((M % 16 + 4) % 16) + 8) % 16 := by rw [hp4]
          _ = (M % 16 + 12) % 16 := (hmodcases (M % 16) hMr).2
          _ = (M + 12) % 16 := hM12.symm
      have hh := hkp.trans hcalc
      simpa [h5] using hh
    · have hkp : kp % 16 = (M + 4 * p) % 16 := by simpa [h7] using hkpmod
      have hp4 : (4 * p) % 16 = 12 := by simpa [h7] using h4p
      have hcalc : (M + 4 * p) % 16 = (M + 12) % 16 := by
        calc
          (M + 4 * p) % 16 = (M % 16 + (4 * p) % 16) % 16 := by rw [Nat.add_mod]
          _ = (M % 16 + 12) % 16 := by rw [hp4]
          _ = (M + 12) % 16 := hM12.symm
      have hh := hkp.trans hcalc
      simpa [h7] using hh
  have hres_q : kq % 16 =
      (if (q % 8 = 1 ∨ q % 8 = 3) then (M + 4) % 16 else (M + 12) % 16) := by
    rcases hq8val with g1 | g3 | g5 | g7
    · have hkq : kq % 16 = (M + 4 * q) % 16 := by simpa [g1] using hkqmod
      have hq4 : (4 * q) % 16 = 4 := by simpa [g1] using h4q
      have hcalc : (M + 4 * q) % 16 = (M + 4) % 16 := by
        calc
          (M + 4 * q) % 16 = (M % 16 + (4 * q) % 16) % 16 := by rw [Nat.add_mod]
          _ = (M % 16 + 4) % 16 := by rw [hq4]
          _ = (M + 4) % 16 := hM4.symm
      have hh := hkq.trans hcalc
      simpa [g1] using hh
    · have hkq : kq % 16 = (M + 4 * q + 8) % 16 := by simpa [g3] using hkqmod
      have hq4 : (4 * q) % 16 = 12 := by simpa [g3] using h4q
      have hcalc : (M + 4 * q + 8) % 16 = (M + 4) % 16 := by
        have hM4q : (M + 4 * q) % 16 = (M % 16 + (4 * q) % 16) % 16 := by rw [Nat.add_mod]
        calc
          (M + 4 * q + 8) % 16 = ((M + 4 * q) % 16 + 8 % 16) % 16 := by rw [Nat.add_mod]
          _ = ((M + 4 * q) % 16 + 8) % 16 := by norm_num
          _ = (((M % 16 + (4 * q) % 16) % 16) + 8) % 16 := by rw [hM4q]
          _ = (((M % 16 + 12) % 16) + 8) % 16 := by rw [hq4]
          _ = (M % 16 + 4) % 16 := (hmodcases (M % 16) hMr).1
          _ = (M + 4) % 16 := hM4.symm
      have hh := hkq.trans hcalc
      simpa [g3] using hh
    · have hkq : kq % 16 = (M + 4 * q + 8) % 16 := by simpa [g5] using hkqmod
      have hq4 : (4 * q) % 16 = 4 := by simpa [g5] using h4q
      have hcalc : (M + 4 * q + 8) % 16 = (M + 12) % 16 := by
        have hM4q : (M + 4 * q) % 16 = (M % 16 + (4 * q) % 16) % 16 := by rw [Nat.add_mod]
        calc
          (M + 4 * q + 8) % 16 = ((M + 4 * q) % 16 + 8 % 16) % 16 := by rw [Nat.add_mod]
          _ = ((M + 4 * q) % 16 + 8) % 16 := by norm_num
          _ = (((M % 16 + (4 * q) % 16) % 16) + 8) % 16 := by rw [hM4q]
          _ = (((M % 16 + 4) % 16) + 8) % 16 := by rw [hq4]
          _ = (M % 16 + 12) % 16 := (hmodcases (M % 16) hMr).2
          _ = (M + 12) % 16 := hM12.symm
      have hh := hkq.trans hcalc
      simpa [g5] using hh
    · have hkq : kq % 16 = (M + 4 * q) % 16 := by simpa [g7] using hkqmod
      have hq4 : (4 * q) % 16 = 12 := by simpa [g7] using h4q
      have hcalc : (M + 4 * q) % 16 = (M + 12) % 16 := by
        calc
          (M + 4 * q) % 16 = (M % 16 + (4 * q) % 16) % 16 := by rw [Nat.add_mod]
          _ = (M % 16 + 12) % 16 := by rw [hq4]
          _ = (M + 12) % 16 := hM12.symm
      have hh := hkq.trans hcalc
      simpa [g7] using hh
  have hmod : kp % 16 = kq % 16 := by
    rw [hres_p, hres_q]
    by_cases hA : (p % 8 = 1 ∨ p % 8 = 3)
    · have hA' : (q % 8 = 1 ∨ q % 8 = 3) := hclass.mp hA
      rw [if_pos hA, if_pos hA']
    · have hA' : ¬ (q % 8 = 1 ∨ q % 8 = 3) := fun hqA => hA (hclass.mpr hqA)
      rw [if_neg hA, if_neg hA']
  have hle : kq ≤ kp := by omega
  have hdvd : 16 ∣ (kp - kq) := by
    have hmodeq : kq ≡ kp [MOD 16] := hmod.symm
    exact (Nat.modEq_iff_dvd' hle).mp hmodeq
  have hpos : 0 < kp - kq := by omega
  have h16 : 16 ≤ kp - kq := Nat.le_of_dvd hpos hdvd
  have hfinal : kq + 16 ≤ kp := by omega
  simpa [kp, kq] using hfinal
-- simp.AI include end: giuga_branch_defect_shift_sixteen
theorem giuga_branch_defect_shift_thirtytwo (M p q r : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ s ∈ M.primeFactors, M / s) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) (hq : q ∈ M.primeFactors) (hr : r ∈ M.primeFactors)
    (hpq : p < q) (hqr : q < r)
    (hclass : (p % 8 = 1 ∨ p % 8 = 3) ↔ (q % 8 = 1 ∨ q % 8 = 3))
    (hclass2 : (q % 8 = 1 ∨ q % 8 = 3) ↔ (r % 8 = 1 ∨ r % 8 = 3)) :
    (M / r + 4) / r + 32 ≤ (M / p + 4) / p := by
  have h1 : (M / q + 4) / q + 16 ≤ (M / p + 4) / p :=
    giuga_branch_defect_shift_sixteen M p q hM hodd hsq h hp hq hpq hclass
  have h2 : (M / r + 4) / r + 16 ≤ (M / q + 4) / q :=
    giuga_branch_defect_shift_sixteen M q r hM hodd hsq h hq hr hqr hclass2
  omega
