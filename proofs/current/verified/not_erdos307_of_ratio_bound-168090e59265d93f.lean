-- source for not_erdos307_of_ratio_bound

-- simp.AI include begin: deficiency_inequality_of_ratio_bound sha256=da8c481acc5aa2607ab73285a22d1ca74b78b5c1e7db4c82d392a50e8963dc9a
-- source for deficiency_inequality_of_ratio_bound

-- simp.AI include begin: two_step_ratio_identity sha256=fbb0ec850f3cf00fa32ab972ee08d6828b71e1bc7ec377ee8b914e12dfe89046
-- placeholder to create the source; real statement appended below

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem inv_sum_eq_div (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by
  have hM0 : (M : ℚ) ≠ 0 := by positivity
  have hstep : ∀ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((M / p : ℕ) : ℚ) / M := by
    intro p hp
    have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hpne : (p : ℚ) ≠ 0 := by
      have h := hpP.ne_zero
      exact_mod_cast h
    have hmul : (p : ℚ) * ((M / p : ℕ) : ℚ) = (M : ℚ) := by
      have h := Nat.mul_div_cancel' hpdvd
      exact_mod_cast h
    have h1 : (p : ℚ)⁻¹ * (M : ℚ) = ((M / p : ℕ) : ℚ) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
    rw [eq_div_iff hM0]
    exact h1
  calc ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      = ∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) / M := Finset.sum_congr rfl hstep
    _ = (∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ)) / M := by rw [Finset.sum_div]
    _ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by rw [Nat.cast_sum]
-- simp.AI include end: inv_sum_eq_div

-- simp.AI include begin: deriv_recip_identity sha256=71f96a845c935e8f11b7ee76a8ca2f859032be15142f0128df729810a1fee4f5
theorem deriv_recip_identity (N : ℕ) (hN : 2 ≤ N) :
    ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) = (N : ℚ) * ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro q hq
  have hqpos : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
  have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hqne : (q : ℚ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have h : (N : ℚ) = (q : ℚ) * ((N / q : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  rw [h, mul_comm (q : ℚ) ((N / q : ℕ) : ℚ)]
  exact (mul_inv_cancel_right₀ hqne ((N / q : ℕ) : ℚ)).symm
-- simp.AI include end: deriv_recip_identity

theorem two_step_ratio_identity (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hN : 2 ≤ (∑ p ∈ M.primeFactors, M / p)) : ((∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, ((∑ p ∈ M.primeFactors, M / p) / q : ℕ)) : ℚ) / (M : ℚ) = (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, (q : ℚ)⁻¹) := by
  set N : ℕ := ∑ p ∈ M.primeFactors, M / p with hNdef
  have hMne : (M : ℚ) ≠ 0 := by positivity
  have h1 : (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℚ))
      = (N : ℚ) * ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
    rw [← Nat.cast_sum]
    exact deriv_recip_identity N hN
  have h2 : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / (M : ℚ) := inv_sum_eq_div M hM hsq
  rw [h1, h2]
  field_simp
-- simp.AI include end: two_step_ratio_identity

-- simp.AI include begin: deriv_gt_self_of_excess sha256=f96e4913767f066c650be5bc65c3b353e03b67904996f1e206b7327c5e9861d9
-- placeholder preamble

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem deriv_gt_self_of_excess (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hS : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) : M < ∑ p ∈ M.primeFactors, M / p := by
  have h := inv_sum_eq_div M hM hsq
  rw [h] at hS
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have h1 : (M : ℚ) < ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) := by
    rw [lt_div_iff₀ hMpos] at hS
    simpa using hS
  exact_mod_cast h1
-- simp.AI include end: deriv_gt_self_of_excess

theorem deficiency_inequality_of_ratio_bound : (∀ M : ℕ, 2 ≤ M → Squarefree M → (1 : ℚ) < (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) → Nat.Coprime M (∑ p ∈ M.primeFactors, M / p) → (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, (q : ℚ)⁻¹) < 1) → (∀ M : ℕ, 2 ≤ M → Squarefree M → (1 : ℚ) < (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) → Nat.Coprime M (∑ p ∈ M.primeFactors, M / p) → (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, (∑ p ∈ M.primeFactors, M / p) / q) < M) := by
  intro hbound M hM hsq hexc hcop
  have hgt : M < ∑ p ∈ M.primeFactors, M / p := deriv_gt_self_of_excess M hM hsq hexc
  have hN2 : 2 ≤ (∑ p ∈ M.primeFactors, M / p) := by omega
  have hkey := two_step_ratio_identity M hM hsq hN2
  have hb := hbound M hM hsq hexc hcop
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hlt : ((∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, ((∑ p ∈ M.primeFactors, M / p) / q : ℕ)) : ℚ) < (M : ℚ) := by
    have h2 : ((∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, ((∑ p ∈ M.primeFactors, M / p) / q : ℕ)) : ℚ) = (M : ℚ) * ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, (q : ℚ)⁻¹)) := by
      rw [← hkey]
      field_simp
    rw [h2]
    nlinarith
  exact_mod_cast hlt
-- simp.AI include end: deficiency_inequality_of_ratio_bound

-- simp.AI include begin: not_erdos307_of_deficiency sha256=0c7160ad38cf4df17aee8aa2ce7bdd83decea125a7dd57dc1d7bd003dfa46e01
-- not_erdos307_of_deficiency: the deficiency inequality refutes the frozen target Erdos307

-- simp.AI include begin: cycle_of_erdos307 sha256=0933474da84049c717d8795f1af0605681088d7ccdadc42a761d267b8e2c0f77
-- cycle_of_erdos307: Erdos307 witness sets yield a coprime squarefree derivative 2-cycle

-- simp.AI include begin: prime_sets_reduction sha256=7b06088ff5dff1322cbe2147e17e111b44c80c0e13703b5a31d0ec6c5c6c242a
theorem prime_sets_reduction (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (h : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    (∀ p, p ∈ P → p ∉ Q) ∧
    (∑ p ∈ P, ((∏ r ∈ P, r) / p : ℕ)) = (∏ q ∈ Q, q) ∧
    (∑ q ∈ Q, ((∏ r ∈ Q, r) / q : ℕ)) = (∏ p ∈ P, p) := by
  classical
  let MP : ℕ := ∏ r ∈ P, r
  let MQ : ℕ := ∏ r ∈ Q, r
  let aP : ℕ := ∑ p ∈ P, MP / p
  let aQ : ℕ := ∑ q ∈ Q, MQ / q
  have hMPpos : 0 < MP := by
    dsimp [MP]
    exact Finset.prod_pos (fun r hr => (hP r hr).pos)
  have hMQpos : 0 < MQ := by
    dsimp [MQ]
    exact Finset.prod_pos (fun r hr => (hQ r hr).pos)
  have haPcast : (aP : ℚ) = ∑ p ∈ P, ((MP / p : ℕ) : ℚ) := by
    dsimp [aP]
    push_cast
    rfl
  have haQcast : (aQ : ℚ) = ∑ q ∈ Q, ((MQ / q : ℕ) : ℚ) := by
    dsimp [aQ]
    push_cast
    rfl
  have hsumP : (∑ p ∈ P, (p : ℚ)⁻¹) = (aP : ℚ) / (MP : ℚ) := by
    rw [haPcast, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p hp
    have hp_prime : Nat.Prime p := hP p hp
    have hp_dvd : p ∣ MP := by
      dsimp [MP]
      exact Finset.dvd_prod_of_mem (fun x => x) hp
    have hmul : MP = p * (MP / p) := (Nat.mul_div_cancel' hp_dvd).symm
    have hposquot : 0 < MP / p := Nat.div_pos (Nat.le_of_dvd hMPpos hp_dvd) hp_prime.pos
    have hcast : (MP : ℚ) = (p : ℚ) * ((MP / p : ℕ) : ℚ) := by exact_mod_cast hmul
    rw [hcast]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    have hk0 : ((MP / p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hposquot)
    field_simp [hp0, hk0]
  have hsumQ : (∑ q ∈ Q, (q : ℚ)⁻¹) = (aQ : ℚ) / (MQ : ℚ) := by
    rw [haQcast, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q hq
    have hq_prime : Nat.Prime q := hQ q hq
    have hq_dvd : q ∣ MQ := by
      dsimp [MQ]
      exact Finset.dvd_prod_of_mem (fun x => x) hq
    have hmul : MQ = q * (MQ / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hposquot : 0 < MQ / q := Nat.div_pos (Nat.le_of_dvd hMQpos hq_dvd) hq_prime.pos
    have hcast : (MQ : ℚ) = (q : ℚ) * ((MQ / q : ℕ) : ℚ) := by exact_mod_cast hmul
    rw [hcast]
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq_prime.ne_zero
    have hk0 : ((MQ / q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hposquot)
    field_simp [hq0, hk0]
  have hprod : ((aP : ℚ) / (MP : ℚ)) * ((aQ : ℚ) / (MQ : ℚ)) = 1 := by
    rw [← hsumP, ← hsumQ]
    exact h
  have hMP0q : (MP : ℚ) ≠ 0 := by exact_mod_cast hMPpos.ne'
  have hMQ0q : (MQ : ℚ) ≠ 0 := by exact_mod_cast hMQpos.ne'
  have hnatQ : (aP : ℚ) * (aQ : ℚ) = (MP : ℚ) * (MQ : ℚ) := by
    have hh := hprod
    field_simp [hMP0q, hMQ0q] at hh
    exact hh
  have hnat : aP * aQ = MP * MQ := by exact_mod_cast hnatQ
  have hPnon : P.Nonempty := by
    by_contra hne
    have hsumzero : (∑ p ∈ P, (p : ℚ)⁻¹) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exact False.elim (hne ⟨p, hp⟩)
    have hh := h
    rw [hsumzero, zero_mul] at hh
    exact zero_ne_one hh
  have hQnon : Q.Nonempty := by
    by_contra hne
    have hsumzero : (∑ q ∈ Q, (q : ℚ)⁻¹) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      exact False.elim (hne ⟨q, hq⟩)
    have hh := h
    rw [hsumzero, mul_zero] at hh
    exact zero_ne_one hh
  have termposP : ∀ p ∈ P, 0 < MP / p := by
    intro p hp
    have hp_prime : Nat.Prime p := hP p hp
    have hp_dvd : p ∣ MP := by
      dsimp [MP]
      exact Finset.dvd_prod_of_mem (fun x => x) hp
    exact Nat.div_pos (Nat.le_of_dvd hMPpos hp_dvd) hp_prime.pos
  have termposQ : ∀ q ∈ Q, 0 < MQ / q := by
    intro q hq
    have hq_prime : Nat.Prime q := hQ q hq
    have hq_dvd : q ∣ MQ := by
      dsimp [MQ]
      exact Finset.dvd_prod_of_mem (fun x => x) hq
    exact Nat.div_pos (Nat.le_of_dvd hMQpos hq_dvd) hq_prime.pos
  have haPpos : 0 < aP := by
    dsimp [aP]
    exact Finset.sum_pos termposP hPnon
  have haQpos : 0 < aQ := by
    dsimp [aQ]
    exact Finset.sum_pos termposQ hQnon
  have prime_dvd_prod : ∀ {r : ℕ} {S : Finset ℕ}, Nat.Prime r →
      r ∣ (∏ x ∈ S, x) → ∃ x ∈ S, r ∣ x := by
    intro r S hr
    induction S using Finset.induction_on with
    | empty =>
      intro hdiv
      rw [Finset.prod_empty] at hdiv
      exact False.elim (hr.ne_one (Nat.dvd_one.mp hdiv))
    | insert a S ha ih =>
      intro hdiv
      rw [Finset.prod_insert ha] at hdiv
      rcases (Nat.Prime.dvd_mul hr).mp hdiv with hdiva | hdivS
      · exact ⟨a, Finset.mem_insert_self a S, hdiva⟩
      · rcases ih hdivS with ⟨x, hx, hxd⟩
        exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩
  have numer_not_dvd : ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
      ∀ r ∈ S, ¬ r ∣ (∑ p ∈ S, (∏ x ∈ S, x) / p) := by
    intro S hS r hr hdiv
    let M : ℕ := ∏ x ∈ S, x
    let A : ℕ := ∑ p ∈ S, M / p
    have hrprime : Nat.Prime r := hS r hr
    have hquot : ∀ p ∈ S, M / p = ∏ x ∈ S.erase p, x := by
      intro p hp
      have hpprime : Nat.Prime p := hS p hp
      have hpdvd : p ∣ M := by
        dsimp [M]
        exact Finset.dvd_prod_of_mem (fun x => x) hp
      have h1 : p * (M / p) = M := Nat.mul_div_cancel' hpdvd
      have h2 : p * (∏ x ∈ S.erase p, x) = M := by
        dsimp [M]
        exact Finset.mul_prod_erase S (fun x => x) hp
      exact Nat.mul_left_cancel hpprime.pos (h1.trans h2.symm)
    have hr_not_dvd_erase : ¬ r ∣ ∏ x ∈ S.erase r, x := by
      intro hd
      rcases prime_dvd_prod hrprime hd with ⟨x, hxmem, hxrd⟩
      have hxprime : Nat.Prime x := hS x (Finset.mem_of_mem_erase hxmem)
      have hxne : x ≠ r := (Finset.mem_erase.mp hxmem).1
      rcases (Nat.dvd_prime hxprime).mp hxrd with hr1 | hrx
      · exact hrprime.ne_one hr1
      · exact hxne hrx.symm
    have hr_not_dvd_r : ¬ r ∣ M / r := by
      rw [hquot r hr]
      exact hr_not_dvd_erase
    have hsumdiv : r ∣ ∑ p ∈ S.erase r, M / p := by
      apply Finset.dvd_sum
      intro p hp
      have hpS : p ∈ S := Finset.mem_of_mem_erase hp
      have hpne : p ≠ r := (Finset.mem_erase.mp hp).1
      have hr_mem_erase : r ∈ S.erase p := by
        exact Finset.mem_erase.mpr ⟨fun h : r = p => hpne h.symm, hr⟩
      have hdvdprod : r ∣ ∏ x ∈ S.erase p, x := by
        exact Finset.dvd_prod_of_mem (fun x => x) hr_mem_erase
      rw [hquot p hpS]
      exact hdvdprod
    have hA_decomp : A = M / r + ∑ p ∈ S.erase r, M / p := by
      dsimp [A]
      exact (Finset.add_sum_erase S (fun p => M / p) hr).symm
    have hdivA : r ∣ A := by simpa [A, M] using hdiv
    have hdiffdvd : r ∣ A - (∑ p ∈ S.erase r, M / p) :=
      Nat.dvd_sub hdivA hsumdiv
    have hdiffeq : A - (∑ p ∈ S.erase r, M / p) = M / r := by
      rw [hA_decomp]
      simp
    have hr_dvd_Mr : r ∣ M / r := by
      simpa [hdiffeq] using hdiffdvd
    exact hr_not_dvd_r hr_dvd_Mr
  have coprime_numer : ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
      Nat.Coprime (∑ p ∈ S, (∏ x ∈ S, x) / p) (∏ x ∈ S, x) := by
    intro S hS
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hgne
    obtain ⟨r, hrprime, hrdvdg⟩ := Nat.exists_prime_and_dvd hgne
    have hrdvdA : r ∣ ∑ p ∈ S, (∏ x ∈ S, x) / p :=
      hrdvdg.trans (Nat.gcd_dvd_left _ _)
    have hrdvdM : r ∣ ∏ x ∈ S, x :=
      hrdvdg.trans (Nat.gcd_dvd_right _ _)
    rcases prime_dvd_prod hrprime hrdvdM with ⟨p, hpS, hrp⟩
    have hpprime : Nat.Prime p := hS p hpS
    rcases (Nat.dvd_prime hpprime).mp hrp with hr1 | hrp_eq
    · exact hrprime.ne_one hr1
    · have hrS : r ∈ S := by simpa [hrp_eq] using hpS
      exact (numer_not_dvd S hS r hrS) hrdvdA
  have hcopP : Nat.Coprime aP MP := by
    simpa [aP, MP] using coprime_numer P hP
  have hcopQ : Nat.Coprime aQ MQ := by
    simpa [aQ, MQ] using coprime_numer Q hQ
  have hdivP : aP ∣ MQ := by
    have hPM : aP ∣ MP * MQ := ⟨aQ, hnat.symm⟩
    exact hcopP.dvd_of_dvd_mul_left hPM
  have hdivQ : aQ ∣ MP := by
    have hQM : aQ ∣ MP * MQ := ⟨aP, by
      rw [hnat.symm, mul_comm aP aQ]⟩
    exact hcopQ.dvd_of_dvd_mul_right hQM
  rcases hdivP with ⟨c, hc⟩
  rcases hdivQ with ⟨d, hd⟩
  have hmulcd : aP * aQ = (aP * aQ) * (c * d) := by
    calc
      aP * aQ = MP * MQ := hnat
      _ = (aQ * d) * (aP * c) := by rw [hd, hc]
      _ = (aP * aQ) * (c * d) := by ring
  have hKpos : 0 < aP * aQ := by exact Nat.mul_pos haPpos haQpos
  have hcd : c * d = 1 := by
    apply Nat.mul_left_cancel hKpos
    rw [mul_one]
    exact hmulcd.symm
  have hc_dvd : c ∣ 1 := ⟨d, hcd.symm⟩
  have hd_dvd : d ∣ 1 := ⟨c, by rw [mul_comm d c]; exact hcd.symm⟩
  have hc1 : c = 1 := Nat.dvd_one.mp hc_dvd
  have hd1 : d = 1 := Nat.dvd_one.mp hd_dvd
  have haP_eq_MQ : aP = MQ := by
    simpa [hc1, mul_one] using hc.symm
  have haQ_eq_MP : aQ = MP := by
    simpa [hd1, mul_one] using hd.symm
  have hdisj : ∀ p, p ∈ P → p ∉ Q := by
    intro p hpP hpQ
    have hp_dvd_MQ : p ∣ MQ := by
      dsimp [MQ]
      exact Finset.dvd_prod_of_mem (fun x => x) hpQ
    have hp_dvd_aP : p ∣ aP := by simpa [haP_eq_MQ] using hp_dvd_MQ
    have hp_not : ¬ p ∣ aP := by
      simpa [aP, MP] using numer_not_dvd P hP p hpP
    exact hp_not hp_dvd_aP
  refine ⟨hdisj, ?_, ?_⟩
  · simpa [aP, MP, MQ] using haP_eq_MQ
  · simpa [aQ, MP, MQ] using haQ_eq_MP
-- simp.AI include end: prime_sets_reduction

theorem cycle_of_erdos307
    (h : ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧
      (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M := by
  obtain ⟨P, Q, hP, hQ, hsum⟩ := h
  obtain ⟨hdisj, hnumP, hnumQ⟩ := prime_sets_reduction P Q hP hQ hsum
  have hPne : P.Nonempty := by
    by_contra hne
    have hzero : (∑ p ∈ P, (p : ℚ)⁻¹) = 0 :=
      Finset.sum_eq_zero (fun p hp => absurd ⟨p, hp⟩ hne)
    rw [hzero, zero_mul] at hsum
    exact zero_ne_one hsum
  have hQne : Q.Nonempty := by
    by_contra hne
    have hzero : (∑ q ∈ Q, (q : ℚ)⁻¹) = 0 :=
      Finset.sum_eq_zero (fun q hq => absurd ⟨q, hq⟩ hne)
    rw [hzero, mul_zero] at hsum
    exact zero_ne_one hsum
  have hsqM : Squarefree (∏ p ∈ P, p) := by
    have hpf : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP
    have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rwa [hpf] at h
  have hsqN : Squarefree (∏ q ∈ Q, q) := by
    have hpf : (∏ q ∈ Q, q).primeFactors = Q := Nat.primeFactors_prod hQ
    have h := Nat.squarefree_prod_primeFactors (∏ q ∈ Q, q)
    rwa [hpf] at h
  have hcop : Nat.Coprime (∏ p ∈ P, p) (∏ q ∈ Q, q) := by
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    refine (hP p hp).coprime_iff_not_dvd.mpr ?_
    intro hdvd
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq (hP p hp) (hQ q hq)).mp hdvd
    exact (hdisj p hp) (hpq ▸ hq)
  have h2M : 2 ≤ ∏ p ∈ P, p := by
    obtain ⟨p, hp⟩ := hPne
    have hle : p ≤ ∏ x ∈ P, x :=
      Finset.single_le_prod (f := fun x => x) (fun i hi => (hP i hi).one_lt.le) hp
    exact le_trans (hP p hp).two_le hle
  have h2N : 2 ≤ ∏ q ∈ Q, q := by
    obtain ⟨q, hq⟩ := hQne
    have hle : q ≤ ∏ x ∈ Q, x :=
      Finset.single_le_prod (f := fun x => x) (fun i hi => (hQ i hi).one_lt.le) hq
    exact le_trans (hQ q hq).two_le hle
  refine ⟨∏ p ∈ P, p, ∏ q ∈ Q, q, h2M, h2N, hcop, hsqM, hsqN, ?_, ?_⟩
  · rw [Nat.primeFactors_prod hP]
    exact hnumP
  · rw [Nat.primeFactors_prod hQ]
    exact hnumQ
-- simp.AI include end: cycle_of_erdos307

-- simp.AI include begin: no_cycle_of_deficiency sha256=e16b9540c2a5fd5f5ccf0d7d9370c6c59026b2191f17e99a5f5f93cb9c774c2c
-- no_cycle_of_deficiency: the deficiency inequality D(D(M)) < M rules out every coprime squarefree derivative 2-cycle

-- simp.AI include begin: derivative_ne_self_of_squarefree sha256=ed10dd3c31c5d758bdc549bd028b5214748ffa009d6b923899df936606133bf5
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

theorem derivative_ne_self_of_squarefree (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) :
    (∑ p ∈ M.primeFactors, M / p) ≠ M := by
  intro h
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < M)
  obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
  have hmod := sum_div_mod_prime_of_mem_primeFactors M p hsq hp
  rw [h, Nat.mod_eq_zero_of_dvd hdvd] at hmod
  have hdvd2 : p ∣ M / p := Nat.dvd_of_mod_eq_zero hmod.symm
  obtain ⟨t, ht⟩ := hdvd2
  have hMeq : p * (M / p) = M := Nat.mul_div_cancel' hdvd
  have hsquare : p * p ∣ M := ⟨t, by rw [← hMeq, ht]; ring⟩
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq) p hprime hsquare
-- simp.AI include end: derivative_ne_self_of_squarefree

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem no_cycle_of_deficiency
    (hdef : ∀ M : ℕ, 2 ≤ M → Squarefree M → (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ →
      Nat.Coprime M (∑ p ∈ M.primeFactors, M / p) →
      (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors,
          (∑ p ∈ M.primeFactors, M / p) / q) < M)
    (h : ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M) : False := by
  obtain ⟨M, N, hM2, hN2, hcop, hsqM, hsqN, hMN, hNM⟩ := h
  rcases lt_trichotomy M N with hlt | heq | hgt
  · have hS : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
      rw [inv_sum_eq_div M hM2 hsqM, hMN]
      have hMpos : (0 : ℚ) < (M : ℚ) := by positivity
      have hq : (M : ℚ) < (N : ℚ) := by exact_mod_cast hlt
      field_simp
      linarith
    have hD := hdef M hM2 hsqM hS (by rw [hMN]; exact hcop)
    rw [hMN] at hD
    omega
  · have hne := derivative_ne_self_of_squarefree M hM2 hsqM
    exact hne (by rw [hMN, ← heq])
  · have hS : (1 : ℚ) < ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
      rw [inv_sum_eq_div N hN2 hsqN, hNM]
      have hNpos : (0 : ℚ) < (N : ℚ) := by positivity
      have hq : (N : ℚ) < (M : ℚ) := by exact_mod_cast hgt
      field_simp
      linarith
    have hcop' : Nat.Coprime N (∑ q ∈ N.primeFactors, N / q) := by
      rw [hNM]; exact hcop.symm
    have hD := hdef N hN2 hsqN hS hcop'
    rw [hNM, hMN] at hD
    omega
-- simp.AI include end: no_cycle_of_deficiency

def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

theorem not_erdos307_of_deficiency
    (hdef : ∀ M : ℕ, 2 ≤ M → Squarefree M → (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ →
      Nat.Coprime M (∑ p ∈ M.primeFactors, M / p) →
      (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors,
          (∑ p ∈ M.primeFactors, M / p) / q) < M)
    (h : Erdos307) : False :=
  no_cycle_of_deficiency hdef (cycle_of_erdos307 h)
-- simp.AI include end: not_erdos307_of_deficiency

theorem not_erdos307_of_ratio_bound : (∀ M : ℕ, 2 ≤ M → Squarefree M → (1 : ℚ) < (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) → Nat.Coprime M (∑ p ∈ M.primeFactors, M / p) → (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, (q : ℚ)⁻¹) < 1) → ¬ (∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) := by
  intro h
  exact not_erdos307_of_deficiency (deficiency_inequality_of_ratio_bound h)
