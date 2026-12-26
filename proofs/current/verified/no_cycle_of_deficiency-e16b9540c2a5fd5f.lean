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
