import Mathlib

-- simp.AI include begin: two_element_side_no_two_sum_form sha256=4c1cafa4a204b01e606fb6679dcf4a074f2780aa983060a2e2c68fd88a1fc910
-- simp.AI include begin: cycle_two_element_side sha256=7c0a98c8ffb99429584658551ba628bca2ad37100946f224981b8e60348f926f
theorem cycle_two_element_side (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hcard : N.primeFactors.card = 2) :
    ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 ≠ q2 ∧ N = q1 * q2 ∧ M = q1 + q2 := by
  obtain ⟨q1, q2, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hq1mem : q1 ∈ N.primeFactors := by rw [hset]; simp
  have hq2mem : q2 ∈ N.primeFactors := by rw [hset]; simp
  have hq1 : Nat.Prime q1 := Nat.prime_of_mem_primeFactors hq1mem
  have hq2 : Nat.Prime q2 := Nat.prime_of_mem_primeFactors hq2mem
  have hprod : N = q1 * q2 := by
    have h := Nat.prod_primeFactors_of_squarefree hsq
    rw [hset, Finset.prod_pair hne] at h
    simpa using h.symm
  have hdiv1 : N / q1 = q2 := by
    rw [hprod, Nat.mul_div_cancel_left q2 hq1.pos]
  have hdiv2 : N / q2 = q1 := by
    rw [hprod, mul_comm, Nat.mul_div_cancel_left q1 hq2.pos]
  have hsum : (∑ r ∈ N.primeFactors, N / r) = q1 + q2 := by
    rw [hset, Finset.sum_pair hne, hdiv1, hdiv2, add_comm]
  exact ⟨q1, q2, hq1, hq2, hne, hprod, by rw [← hsum]; exact hNM.symm⟩
-- simp.AI include end: cycle_two_element_side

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

theorem two_element_side_no_two_sum_form (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) (h2M : (2 : ℕ) ∉ M.primeFactors) :
    ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = 2 - 4 / (M : ℚ) := by
  obtain ⟨q1, q2, hq1p, hq2p, hne, hNprod, hMsum⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcardN
  have hex : ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ 0 < r ∧ r < s ∧ M = r + s ∧ N = r * s := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨q1, q2, hq1p, hq2p, hq1p.pos, h, hMsum, hNprod⟩
    · exact ⟨q2, q1, hq2p, hq1p, hq2p.pos, h, by omega, by rw [hNprod, mul_comm]⟩
  obtain ⟨r, s, hrp, hsp, hr0, hrs, hMs, hNs⟩ := hex
  have hSeq : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = (N : ℚ) / (M : ℚ) := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hr2 : r = 2 := by
    by_contra hne2
    have hro : Odd r := Nat.Prime.odd_of_ne_two hrp hne2
    have hs2 : s ≠ 2 := by
      have h1 := hrs
      have h2 := hrp.two_le
      omega
    have hso : Odd s := Nat.Prime.odd_of_ne_two hsp hs2
    obtain ⟨a, ha⟩ := hro
    obtain ⟨b, hb2⟩ := hso
    have h2dvdM : 2 ∣ M := ⟨a + b + 1, by rw [hMs, ha, hb2]; ring⟩
    exact h2M (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvdM, by omega⟩)
  rw [hSeq, hNs, hMs, hr2]
  push_cast
  have hden : (2 : ℚ) + (s : ℚ) ≠ 0 := by
    have h1 : (1 : ℚ) ≤ (s : ℚ) := by
      have := hsp.two_le
      exact_mod_cast (by omega : 1 ≤ s)
    linarith
  field_simp
  ring
-- simp.AI include end: two_element_side_no_two_sum_form

theorem two_element_side_card_ge_sixteen_components (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) (hcardM : 16 ≤ M.primeFactors.card) :
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = 2 - 4 / (M : ℚ) ∧ 2 ∣ M) ∨
      (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = 2 - 4 / (M : ℚ) ∧ ¬ 2 ∣ M) ∨
      (2 ∣ M) ∨ (¬ 2 ∣ M) := by
  by_cases h2M : (2 : ℕ) ∈ M.primeFactors
  · have h2dvd : 2 ∣ M := (Nat.mem_primeFactors.mp h2M).2.1
    exact Or.inr (Or.inr (Or.inl h2dvd))
  · have h2ndvd : ¬ (2 ∣ M) := by
      intro hd
      exact h2M (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, by omega⟩)
    exact Or.inr (Or.inr (Or.inr h2ndvd))
