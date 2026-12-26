-- source for no_cycle_of_ratio_bound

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

theorem no_cycle_of_ratio_bound : (∀ M : ℕ, 2 ≤ M → Squarefree M → (1 : ℚ) < (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) → Nat.Coprime M (∑ p ∈ M.primeFactors, M / p) → (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, (q : ℚ)⁻¹) < 1) → ¬ (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M) := by
  intro h
  exact no_cycle_of_deficiency (deficiency_inequality_of_ratio_bound h)
