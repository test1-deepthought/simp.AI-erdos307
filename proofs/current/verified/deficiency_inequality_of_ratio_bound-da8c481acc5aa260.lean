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
