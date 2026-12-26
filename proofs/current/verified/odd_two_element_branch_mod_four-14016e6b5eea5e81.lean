-- odd two-element branch: parity and reciprocal excess

-- simp.AI include begin: two_element_odd_recip_excess sha256=c7e7b9ffd1d06a60ae35658234ff7c2c3e2819ea1c715d2f130fbf12afa1d616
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

theorem two_element_odd_recip_excess (M N q1 q2 : ℕ) (hM2 : 2 ≤ M) (hN2 : 2 ≤ N)
    (hsqM : Squarefree M) (hM : M = q1 + q2) (hN : N = q1 * q2)
    (hNM : (∑ q ∈ M.primeFactors, M / q) = N)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2) :
    (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  have hq1ge : 3 ≤ q1 := by
    obtain ⟨k, hk⟩ := hodd1
    have := hq1.two_le
    omega
  have hq2ge : 3 ≤ q2 := by
    obtain ⟨k, hk⟩ := hodd2
    have := hq2.two_le
    omega
  have hNgt : q1 + q2 < q1 * q2 := by nlinarith
  have hcast : ((q1 + q2 : ℕ) : ℚ) < ((q1 * q2 : ℕ) : ℚ) := by exact_mod_cast hNgt
  rw [inv_sum_eq_div M hM2 hsqM, hNM, hM, hN]
  have hpos : (0 : ℚ) < ((q1 + q2 : ℕ) : ℚ) := by positivity
  rw [one_lt_div hpos]
  exact hcast
-- simp.AI include end: two_element_odd_recip_excess

-- simp.AI include begin: squarefree_even_mod_four sha256=04baa2356fb4cc5f8c0451d499526f91ea113894cf1a958d6f7943e9c24b3b12
theorem squarefree_even_mod_four : ∀ n : ℕ, Squarefree n → Even n → n % 4 = 2 := by
  intro n hsq hev
  obtain ⟨m, hm⟩ := hev
  rw [hm] at hsq ⊢
  have h2 : ¬ (2 * 2 ∣ m + m) :=
    (Nat.squarefree_iff_prime_squarefree.mp hsq) 2 (by norm_num)
  have hm2 : ¬ (2 ∣ m) := by
    intro h
    apply h2
    obtain ⟨k, rfl⟩ := h
    exact ⟨k, by ring⟩
  omega
-- simp.AI include end: squarefree_even_mod_four

theorem odd_two_element_branch_mod_four (M N q1 q2 : ℕ) (hM2 : 2 ≤ M) (hN2 : 2 ≤ N)
    (hsqM : Squarefree M) (hM : M = q1 + q2) (hN : N = q1 * q2)
    (hNM : (∑ q ∈ M.primeFactors, M / q) = N)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2) :
    M % 4 = 2 ∧ (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  constructor
  · have hEven : Even M := by
      rw [hM]
      exact Odd.add_odd hodd1 hodd2
    exact squarefree_even_mod_four M hsqM hEven
  · exact two_element_odd_recip_excess M N q1 q2 hM2 hN2 hsqM hM hN hNM hq1 hq2 hodd1 hodd2
