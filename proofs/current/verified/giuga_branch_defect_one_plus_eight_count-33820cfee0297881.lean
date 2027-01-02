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

theorem giuga_branch_defect_one_plus_eight_count (M p : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) :
    1 + 8 * (M.primeFactors.filter (fun q => p < q)).card ≤ (M / p + 4) / p := by
  classical
  let S := M.primeFactors.filter (fun q => p < q)
  have hS : ∀ q ∈ S, q ∈ M.primeFactors ∧ p < q := by
    intro q hq
    exact ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have hbase : ∀ r ∈ M.primeFactors, 1 ≤ (M / r + 4) / r := by
    intro r hr
    have hdiv := giuga_prime_dvd_cofactor_add_four M hsq hM h r hr
    obtain ⟨t, ht⟩ := hdiv
    have hr_pos : 0 < r := (Nat.mem_primeFactors.mp hr).1.pos
    have ht_ne : t ≠ 0 := by
      intro h0
      have hz : M / r + 4 = 0 := by rw [ht, h0, mul_zero]
      have hpos : 0 < M / r + 4 := by positivity
      exact (Nat.ne_of_gt hpos) hz
    have hcalc : (M / r + 4) / r = t := by
      rw [ht, mul_comm r t, Nat.mul_div_cancel t hr_pos]
    rw [hcalc]
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero ht_ne)
  have key : ∀ T : Finset ℕ, ∀ r : ℕ, r ∈ M.primeFactors →
      (∀ q ∈ T, q ∈ M.primeFactors ∧ r < q) →
      1 + 8 * T.card ≤ (M / r + 4) / r := by
    intro T
    induction T using Finset.induction_on_min with
    | empty =>
        intro r hr _
        exact hbase r hr
    | insert a T hlt ih =>
        intro r hr hT
        have hra_pair := hT a (Finset.mem_insert_self a T)
        have ha_mem : a ∈ M.primeFactors := hra_pair.1
        have hra : r < a := hra_pair.2
        have hTsub : ∀ q ∈ T, q ∈ M.primeFactors ∧ a < q := by
          intro q hq
          have hqmem := (hT q (Finset.mem_insert_of_mem hq)).1
          exact ⟨hqmem, hlt q hq⟩
        have ihval := ih a ha_mem hTsub
        have hgap := giuga_branch_defect_shift_eight M r a hM hodd hsq h hr ha_mem hra
        have hnot : a ∉ T := by
          intro hmem
          have := hlt a hmem
          exact lt_irrefl a this
        have hcard : (insert a T).card = T.card + 1 :=
          Finset.card_insert_of_notMem hnot
        have hrear : 1 + 8 * (insert a T).card = 1 + 8 * T.card + 8 := by
          rw [hcard]; ring
        rw [hrear]
        exact le_trans (Nat.add_le_add_right ihval 8) hgap
  exact key S p hp hS
