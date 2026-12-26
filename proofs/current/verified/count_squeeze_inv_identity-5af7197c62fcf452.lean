-- count_squeeze_inv_identity

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree

-- simp.AI include begin: cycle_prime_sq_bound sha256=c7dfe2665ffd5c5812ba98b77c09eb05e99e6c75152057abb87ab9962db51d47
theorem cycle_quad_identity (M N q : ℕ) (hsq : Squarefree N) (hq : q ∈ N.primeFactors)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) :
    q ^ 2 * (∑ r ∈ (N / q).primeFactors, (N / q) / r) + N = q * M := by
  have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqpos : 0 < q := hqP.pos
  have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hNne : N ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
  have hmul : q * (N / q) = N := Nat.mul_div_cancel' hdvd
  have hN'ne : N / q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    omega
  have hnotdvd : ¬ q ∣ N / q := by
    intro h
    obtain ⟨k, hk⟩ := h
    have hqq : q * q ∣ N := ⟨k, by rw [← hmul, hk, mul_assoc]⟩
    exact ((Nat.squarefree_iff_prime_squarefree.mp hsq) q hqP) hqq
  have hpf : N.primeFactors = insert q (N / q).primeFactors := by
    conv_lhs => rw [← hmul]
    rw [Nat.primeFactors_mul hqpos.ne' hN'ne, hqP.primeFactors, Finset.singleton_union]
  have hqnotmem : q ∉ (N / q).primeFactors := fun h => hnotdvd (Nat.dvd_of_mem_primeFactors h)
  have herase : N.primeFactors.erase q = (N / q).primeFactors := by
    rw [hpf]
    exact Finset.erase_insert hqnotmem
  have hterm : ∀ r ∈ (N / q).primeFactors, N / r = q * ((N / q) / r) := by
    intro r hr
    have hrP : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    have hrdvd : r ∣ N / q := Nat.dvd_of_mem_primeFactors hr
    have hNr : N / q = r * ((N / q) / r) := (Nat.mul_div_cancel' hrdvd).symm
    have hstep : q * (r * ((N / q) / r)) = N := by
      rw [← hNr]
      exact hmul
    have hrow : N = r * (q * ((N / q) / r)) := by
      conv_lhs => rw [← hstep]
      ring
    conv_lhs => rw [hrow]
    exact Nat.mul_div_cancel_left (q * ((N / q) / r)) hrP.pos
  have hsum : ∑ r ∈ (N / q).primeFactors, N / r
      = q * ∑ r ∈ (N / q).primeFactors, (N / q) / r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have hsplit : M = N / q + q * ∑ r ∈ (N / q).primeFactors, (N / q) / r := by
    have h1 := (Finset.add_sum_erase N.primeFactors (fun r => N / r) hq).symm
    rw [herase, hsum] at h1
    rw [← hNM]
    exact h1
  have hfin : q * M
      = q * (N / q) + q * (q * ∑ r ∈ (N / q).primeFactors, (N / q) / r) := by
    rw [hsplit]
    ring
  rw [hmul] at hfin
  rw [hfin]
  ring

theorem cycle_prime_sq_bound (M N q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hq : q ∈ N.primeFactors) (hNM : (∑ r ∈ N.primeFactors, N / r) = M) :
    N + q ^ 2 ≤ q * M := by
  have hid := cycle_quad_identity M N q hsq hq hNM
  have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqpos : 0 < q := hqP.pos
  have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hmul : q * (N / q) = N := Nat.mul_div_cancel' hdvd
  have hN'ne0 : N / q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    omega
  have hN'ge2 : 2 ≤ N / q := by
    rcases Nat.lt_or_ge (N / q) 2 with h2 | h2
    · exfalso
      have hle1 : N / q ≤ 1 := Nat.lt_succ_iff.mp h2
      have hEq : N / q = 1 := by
        rcases Nat.lt_or_ge (N / q) 1 with h0 | h0
        · exact absurd (Nat.lt_one_iff.mp h0) hN'ne0
        · exact le_antisymm hle1 h0
      have hNq : N = q := by rw [← hmul, hEq, mul_one]
      have hpfq : N.primeFactors = {q} := by rw [hNq, hqP.primeFactors]
      rw [hpfq, Finset.sum_singleton, hNq, Nat.div_self hqP.pos] at hNM
      omega
    · exact h2
  have hD1 : 1 ≤ ∑ r ∈ (N / q).primeFactors, (N / q) / r := by
    obtain ⟨r, hrP, hrdvd⟩ := Nat.exists_prime_and_dvd (n := N / q) (by omega)
    have hmem : r ∈ (N / q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hrP, hrdvd, hN'ne0⟩
    have hterm1 : 1 ≤ (N / q) / r := by
      rcases Nat.eq_zero_or_pos ((N / q) / r) with h | h
      · exfalso
        have h2 := Nat.div_mul_cancel hrdvd
        rw [h, zero_mul] at h2
        exact hN'ne0 h2.symm
      · exact h
    exact le_trans hterm1 (Finset.single_le_sum (fun i _ => Nat.zero_le _) hmem)
  have hsq2 : q ^ 2 ≤ q ^ 2 * ∑ r ∈ (N / q).primeFactors, (N / q) / r := by
    have h := Nat.mul_le_mul_left (q ^ 2) hD1
    simpa using h
  omega
-- simp.AI include end: cycle_prime_sq_bound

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

theorem count_squeeze_inv_identity (M N r k : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hrN : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hcard : N.primeFactors.card = k)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    r ^ k ≤ N ∧ N + r ^ 2 ≤ r * M ∧ (N : ℚ) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = M := by
  refine ⟨?_, ?_, ?_⟩
  · have hprod := prod_primeFactors_squarefree N hsqN
    calc r ^ k = ∏ p ∈ N.primeFactors, r := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ p ∈ N.primeFactors, p := by
        apply Finset.prod_le_prod
        intro p hp
        exact hrmin p hp
      _ = N := hprod.symm
  · exact cycle_prime_sq_bound M N r hM hN hsqN hrN hNM
  · have hinv := inv_sum_eq_div N hN hsqN
    rw [hinv, hNM]
    have hNq : (N : ℚ) ≠ 0 := by positivity
    field_simp
