import Mathlib

-- simp.AI include begin: giuga_branch_defect_one_plus_eight_count sha256=33820cfee0297881e316f6b3fd12038f5f48d31e233e6836b97fcd300d587e5d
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
-- simp.AI include end: giuga_branch_defect_one_plus_eight_count

-- simp.AI include begin: giuga_branch_defect_weighted_sum sha256=dc29955c90e14450233c20fc6c4dbc8bf57f1809a22bd2ef2c8e7a0e3381b933
-- defect weighted sum identity for the Giuga branch

-- simp.AI include begin: giuga_branch_local_congruence sha256=c0dd5fb13a7904d4c76e44190c9980d0768e9e7ceac6e1f62b41648f6ef0dd49
def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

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


theorem giuga_branch_local_congruence (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hp : p ∈ M.primeFactors)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    p ∣ M / p + 4 :=
  dvd_div_add_four_of_deriv_eq_two_mul_sub_four M p hsq hp hM h
-- duplicate declaration removed; the wrapper for giuga_branch_local_congruence remains below
-- simp.AI include end: giuga_branch_local_congruence

theorem giuga_branch_defect_weighted_sum (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∑ p ∈ M.primeFactors, p * ((M / p + 4) / p)) = 2 * M - 4 + 4 * M.primeFactors.card := by
  have hdvd : ∀ p ∈ M.primeFactors, p ∣ (M / p + 4) :=
    fun p hp => giuga_branch_local_congruence M p hM hsq hp h
  have h1 : ∀ p ∈ M.primeFactors, p * ((M / p + 4) / p) = M / p + 4 := by
    intro p hp
    have h2 : (M / p + 4) / p * p = M / p + 4 := Nat.div_mul_cancel (hdvd p hp)
    rw [mul_comm, h2]
  calc ∑ p ∈ M.primeFactors, p * ((M / p + 4) / p)
      = ∑ p ∈ M.primeFactors, (M / p + 4) := Finset.sum_congr rfl h1
    _ = (∑ p ∈ M.primeFactors, M / p) + ∑ p ∈ M.primeFactors, (4 : ℕ) := Finset.sum_add_distrib
    _ = 2 * M - 4 + 4 * M.primeFactors.card := by
        rw [h, Finset.sum_const, smul_eq_mul, mul_comm M.primeFactors.card 4]
-- simp.AI include end: giuga_branch_defect_weighted_sum

-- simp.AI include begin: sum_ge_card_choose_add sha256=cd440f62d10203c5d49c63c2b09cb32ca5cf80dc6143f040ca4eff49fd627ba8
theorem sum_ge_card_choose_add (s : Finset ℕ) (c : ℕ) (hc : ∀ x ∈ s, c ≤ x) :
    2 * (c : ℤ) * (s.card : ℤ) + (s.card : ℤ) * ((s.card : ℤ) - 1) ≤ 2 * (∑ x ∈ s, (x : ℤ)) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have hc_s : ∀ x ∈ s, c ≤ x := fun x hx => hc x (Finset.mem_insert_of_mem hx)
    have hca : c ≤ a := hc a (Finset.mem_insert_self a s)
    have ha_not : a ∉ s := fun h => by have := hlt a h; exact lt_irrefl a this
    have ih' := ih hc_s
    have hsub : s ⊆ Finset.Icc c (a - 1) := by
      intro x hx
      have h1 : c ≤ x := hc_s x hx
      have h2 : x ≤ a - 1 := by have := hlt x hx; omega
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hda : c + s.card ≤ a := by
      by_cases hca' : c < a
      · have h1 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h1
        have hcX : c ≤ (a - 1) + 1 := by omega
        have h2 : s.card + c ≤ (a - 1) + 1 := (Nat.le_sub_iff_add_le hcX).mp h1
        omega
      · have hceq : a = c := by omega
        have hse : s = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have h1 := hc_s x hx
          have h2 := hlt x hx
          omega
        simpa [hse] using hca
    have hsum_insert : ∑ x ∈ insert a s, (x : ℤ) = (a : ℤ) + ∑ x ∈ s, (x : ℤ) := by
      rw [Finset.sum_insert ha_not]
    have hcard_insert : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha_not
    rw [hsum_insert, hcard_insert]
    push_cast
    have hcaZ : (c : ℤ) ≤ (a : ℤ) := by exact_mod_cast hca
    have hdaZ : (c : ℤ) + (s.card : ℤ) ≤ (a : ℤ) := by exact_mod_cast hda
    nlinarith [ih', hcaZ, hdaZ]
-- simp.AI include end: sum_ge_card_choose_add

-- simp.AI include begin: pair_sum_gap_lower sha256=beb204582b8b26f63afefb9472d210bc0a0c3a57091e8c11c916f794d79a290b
theorem pair_sum_gap_lower (s : Finset ℕ) (c : ℕ) (hc : ∀ x ∈ s, c ≤ x) :
    3 * (c : ℤ) * (s.card : ℤ) * ((s.card : ℤ) - 1) + (s.card : ℤ) * ((s.card : ℤ) - 1) * ((s.card : ℤ) - 2) ≤ 6 * ((∑ p ∈ s, p * (s.filter (fun q => p < q)).card : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have hc_s : ∀ x ∈ s, c ≤ x := fun x hx => hc x (Finset.mem_insert_of_mem hx)
    have ha_not : a ∉ s := fun h => by have := hlt a h; exact lt_irrefl a this
    have ih' := ih hc_s
    have hsum := sum_ge_card_choose_add s c hc_s
    have hcard_insert : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha_not
    have hpair : (∑ p ∈ insert a s, p * ((insert a s).filter (fun q => p < q)).card)
        = (∑ p ∈ s, p * ((s.filter (fun q => p < q)).card + 1)) := by
      rw [Finset.sum_insert ha_not]
      have hzero : ((insert a s).filter (fun q => a < q)).card = 0 := by
        rw [Finset.card_eq_zero]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_insert] at hq
        rcases hq.1 with rfl | hmem
        · omega
        · have := hlt q hmem
          omega
      rw [hzero, mul_zero, zero_add]
      apply Finset.sum_congr rfl
      intro p hp
      congr 1
      have hfilt : (insert a s).filter (fun q => p < q)
          = insert a (s.filter (fun q => p < q)) := by
        rw [Finset.filter_insert]
        simp [hlt p hp]
      rw [hfilt]
      have hnot : a ∉ s.filter (fun q => p < q) := fun h =>
        ha_not (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem hnot]
    have hsplit : ((∑ p ∈ insert a s, p * ((insert a s).filter (fun q => p < q)).card : ℕ) : ℤ)
        = ((∑ p ∈ s, p * (s.filter (fun q => p < q)).card : ℕ) : ℤ) + (∑ p ∈ s, (p : ℤ)) := by
      rw [hpair]
      push_cast
      simp only [mul_add, mul_one, Finset.sum_add_distrib]
    rw [hsplit, hcard_insert]
    push_cast
    have ihZ := ih'
    push_cast at ihZ
    ring_nf at ihZ ⊢
    have hsum' : 2 * (c : ℤ) * (s.card : ℤ) + (s.card : ℤ) * ((s.card : ℤ) - 1)
        ≤ 2 * (∑ x ∈ s, (x : ℤ)) := hsum
    nlinarith [ihZ, hsum']
-- simp.AI include end: pair_sum_gap_lower

theorem giuga_branch_cubic_weight_bound (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    8 * M.primeFactors.card ^ 3 + 51 * M.primeFactors.card ^ 2 + 24
      ≤ 12 * M + 65 * M.primeFactors.card := by
  classical
  let s := M.primeFactors
  have hsprime : ∀ p ∈ s, 3 ≤ p := by
    intro p hp
    have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hp2 : 2 ≤ p := hpp.two_le
    have hpne : p ≠ 2 := by
      intro h2
      have h2dvd : 2 ∣ M := by simpa [h2] using hp_dvd
      rcases hodd with ⟨k, hk⟩
      rcases h2dvd with ⟨t, ht⟩
      omega
    omega
  have hgap : ∀ p ∈ s, 1 + 8 * (s.filter (fun q => p < q)).card ≤ (M / p + 4) / p := by
    intro p hp
    exact giuga_branch_defect_one_plus_eight_count M p hM hodd hsq h hp
  have hpoint : ∀ p ∈ s, p * (1 + 8 * (s.filter (fun q => p < q)).card)
      ≤ p * ((M / p + 4) / p) := by
    intro p hp
    exact Nat.mul_le_mul_left p (hgap p hp)
  have hsum1 : (∑ p ∈ s, p * (1 + 8 * (s.filter (fun q => p < q)).card))
      ≤ ∑ p ∈ s, p * ((M / p + 4) / p) := Finset.sum_le_sum hpoint
  have hw := giuga_branch_defect_weighted_sum M hM hsq h
  let Pn : ℕ := ∑ p ∈ s, p * (s.filter (fun q => p < q)).card
  have hleft : (∑ p ∈ s, p * (1 + 8 * (s.filter (fun q => p < q)).card))
      = (∑ p ∈ s, p) + 8 * Pn := by
    dsimp only [Pn]
    calc
      (∑ p ∈ s, p * (1 + 8 * (s.filter (fun q => p < q)).card))
          = ∑ p ∈ s, (p + 8 * (p * (s.filter (fun q => p < q)).card)) := by
              apply Finset.sum_congr rfl
              intro p hp
              ring
      _ = (∑ p ∈ s, p) + ∑ p ∈ s, 8 * (p * (s.filter (fun q => p < q)).card) :=
              Finset.sum_add_distrib
      _ = (∑ p ∈ s, p) + 8 * ∑ p ∈ s, p * (s.filter (fun q => p < q)).card := by
              rw [← Finset.mul_sum]
  have hmainNat : (∑ p ∈ s, p) + 8 * Pn ≤ 2 * M - 4 + 4 * M.primeFactors.card := by
    calc
      (∑ p ∈ s, p) + 8 * Pn
          = ∑ p ∈ s, p * (1 + 8 * (s.filter (fun q => p < q)).card) := hleft.symm
      _ ≤ ∑ p ∈ s, p * ((M / p + 4) / p) := hsum1
      _ = 2 * M - 4 + 4 * M.primeFactors.card := by
            simpa [s] using hw
  have h4M : 4 ≤ 2 * M := by omega
  have hmainNat' : (∑ p ∈ s, p) + 8 * Pn + 4 ≤ 2 * M + 4 * M.primeFactors.card := by
    have htmp := Nat.add_le_add_right hmainNat 4
    omega
  have hmainZ : ((∑ p ∈ s, p : ℕ) : ℤ) + 8 * (Pn : ℤ) + 4
      ≤ 2 * (M : ℤ) + 4 * (M.primeFactors.card : ℤ) := by
    exact_mod_cast hmainNat'
  have hcast_sum : ((∑ p ∈ s, p : ℕ) : ℤ) = ∑ p ∈ s, (p : ℤ) := by
    push_cast
    rfl
  have hA := sum_ge_card_choose_add s 3 hsprime
  have hB := pair_sum_gap_lower s 3 hsprime
  have hPB : (Pn : ℤ) = ((∑ p ∈ s, p * (s.filter (fun q => p < q)).card : ℕ) : ℤ) := by
    dsimp only [Pn]
  have hscard : (s.card : ℤ) = (M.primeFactors.card : ℤ) := by rfl
  let W : ℤ := (M.primeFactors.card : ℤ)
  let A : ℤ := ∑ p ∈ s, (p : ℤ)
  let P : ℤ := ((∑ p ∈ s, p * (s.filter (fun q => p < q)).card : ℕ) : ℤ)
  have hA_W : 2 * 3 * W + W * (W - 1) ≤ 2 * A := by
    have htmp := hA
    rw [hscard] at htmp
    simpa [W, A] using htmp
  have hB_W : 3 * 3 * W * (W - 1) + W * (W - 1) * (W - 2) ≤ 6 * P := by
    have htmp := hB
    rw [hscard] at htmp
    simpa [W, P] using htmp
  have hmain_W : A + 8 * P + 4 ≤ 2 * (M : ℤ) + 4 * W := by
    have htmp := hmainZ
    rw [hcast_sum] at htmp
    rw [hPB] at htmp
    simpa [A, P, W] using htmp
  have hA3 : 3 * W ^ 2 + 15 * W ≤ 6 * A := by nlinarith [hA_W]
  have hB8 : 8 * W ^ 3 + 48 * W ^ 2 - 56 * W ≤ 48 * P := by nlinarith [hB_W]
  have hcombined : 8 * W ^ 3 + 51 * W ^ 2 + 24 ≤ 12 * (M : ℤ) + 65 * W := by
    nlinarith [hmain_W, hA3, hB8]
  have hZ : (8 : ℤ) * (M.primeFactors.card : ℤ) ^ 3
      + 51 * (M.primeFactors.card : ℤ) ^ 2 + 24
      ≤ 12 * (M : ℤ) + 65 * (M.primeFactors.card : ℤ) := by
    simpa [W] using hcombined
  exact_mod_cast hZ
