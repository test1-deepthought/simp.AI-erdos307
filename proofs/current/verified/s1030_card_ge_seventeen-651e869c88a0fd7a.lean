import Mathlib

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

-- simp.AI include begin: s1030_recip_sum_identity sha256=d5bb4c18dfe7a1c032b95e14895eca82b50827e6625cf9101fd063c6e545268a
-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem s1030_recip_sum_identity (s : ℕ) (hsq : Squarefree s) (hs2 : 2 ≤ s)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    10 * (s : ℚ) * (∑ p ∈ s.primeFactors, (p : ℚ)⁻¹) = 23 * s - 9 := by
  have hD := inv_sum_eq_div s hs2 hsq
  have hsne : (s : ℚ) ≠ 0 := by
    have : s ≠ 0 := by omega
    exact_mod_cast this
  have hsmul : (s : ℚ) * (∑ p ∈ s.primeFactors, (p : ℚ)⁻¹)
      = ((∑ p ∈ s.primeFactors, s / p : ℕ) : ℚ) := by
    rw [hD]
    field_simp
  have h10 : 10 * (∑ p ∈ s.primeFactors, s / p : ℕ) = 23 * s - 9 := by omega
  have hcast : ((10 * (∑ p ∈ s.primeFactors, s / p : ℕ) : ℕ) : ℚ)
      = 23 * (s : ℚ) - 9 := by
    rw [h10]
    rw [Nat.cast_sub (by omega : 9 ≤ 23 * s)]
    push_cast
    ring
  rw [mul_assoc, hsmul, ← hcast]
  push_cast
  ring
-- simp.AI include end: s1030_recip_sum_identity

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

-- simp.AI include begin: seven_pow_card_le_of_primeFactors_ge_seven sha256=ed2458243d333a524ae4550494f19b9fd6db83e4c63f1798de5438968ceadf17
theorem seven_pow_card_le_of_primeFactors_ge_seven (N : ℕ) (hsq : Squarefree N)
    (hge : ∀ r ∈ N.primeFactors, 7 ≤ r) : 7 ^ N.primeFactors.card ≤ N := by
  have hN : N = ∏ p ∈ N.primeFactors, p := prod_primeFactors_squarefree N hsq
  calc 7 ^ N.primeFactors.card
      = ∏ _p ∈ N.primeFactors, (7 : ℕ) := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ N.primeFactors, p :=
        Finset.prod_le_prod (fun p hp => hge p hp)
    _ = N := hN.symm
-- simp.AI include end: seven_pow_card_le_of_primeFactors_ge_seven

-- simp.AI include begin: s1030_card_ge_three sha256=e1077148e9707c5cd574f49a6581760eaffaa5c6ab82c068a60e2c1a46d1ca38
theorem s1030_card_ge_three (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    3 ≤ s.primeFactors.card := by
  by_contra h
  have hc : s.primeFactors.card ≤ 2 := by omega
  interval_cases hcard : s.primeFactors.card
  · have hset : s.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
    have hsum0 : (∑ p ∈ s.primeFactors, s / p) = 0 := by rw [hset]; simp
    have hs1 : s = 1 := by
      have hh := Nat.prod_primeFactors_of_squarefree hsq
      rw [hset] at hh
      simpa using hh.symm
    rw [hsum0, hs1] at hB
    simp at hB
  · obtain ⟨p, hset⟩ := Finset.card_eq_one.mp hcard
    have hpmem : p ∈ s.primeFactors := by rw [hset]; simp
    have hp7 : 7 ≤ p := hpr p hpmem
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpmem
    have hs : s = p := by
      have hh := Nat.prod_primeFactors_of_squarefree hsq
      rw [hset] at hh
      simpa using hh.symm
    have hsum : (∑ q ∈ s.primeFactors, s / q) = 1 := by
      rw [hset]
      simp only [Finset.sum_singleton]
      rw [hs]
      exact Nat.div_self hp.pos
    rw [hsum, hs] at hB
    omega
  · obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
    have hamem : a ∈ s.primeFactors := by rw [hset]; simp
    have hbmem : b ∈ s.primeFactors := by rw [hset]; simp
    have ha7 : 7 ≤ a := hpr a hamem
    have hb7 : 7 ≤ b := hpr b hbmem
    have ha : Nat.Prime a := Nat.prime_of_mem_primeFactors hamem
    have hb : Nat.Prime b := Nat.prime_of_mem_primeFactors hbmem
    have hprod : s = a * b := by
      have hh := Nat.prod_primeFactors_of_squarefree hsq
      rw [hset, Finset.prod_pair hab] at hh
      simpa using hh.symm
    have hdiva : s / a = b := by rw [hprod, Nat.mul_div_cancel_left b ha.pos]
    have hdivb : s / b = a := by rw [hprod, mul_comm, Nat.mul_div_cancel_left a hb.pos]
    have hsum : (∑ q ∈ s.primeFactors, s / q) = b + a := by
      rw [hset, Finset.sum_pair hab, hdiva, hdivb, add_comm]
    rw [hsum, hprod] at hB
    have h1 : 7 * a ≤ a * b := by nlinarith [ha7, hb7]
    have h2 : 7 * b ≤ a * b := by nlinarith [ha7, hb7]
    nlinarith [h1, h2, ha7, hb7, hB]
-- simp.AI include end: s1030_card_ge_three

theorem s1030_card_ge_seventeen (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    17 ≤ s.primeFactors.card := by
  have hcard3 : 3 ≤ s.primeFactors.card := s1030_card_ge_three s hsq hpr hB
  have hsge : 343 ≤ s := by
    have h7 := seven_pow_card_le_of_primeFactors_ge_seven s hsq hpr
    have hpow : 7 ^ 3 ≤ 7 ^ s.primeFactors.card :=
      pow_le_pow_right₀ (by norm_num) hcard3
    calc (343 : ℕ) = 7 ^ 3 := by norm_num
      _ ≤ 7 ^ s.primeFactors.card := hpow
      _ ≤ s := h7
  have hs2 : 2 ≤ s := by omega
  have hrecip := s1030_recip_sum_identity s hsq hs2 hB
  have hsQ : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
  have hbound : (∑ p ∈ s.primeFactors, (p : ℚ)⁻¹)
      ≤ (s.primeFactors.card : ℚ) * (1 / 7) := by
    have hterm : ∀ p ∈ s.primeFactors, (p : ℚ)⁻¹ ≤ (1 / 7 : ℚ) := by
      intro p hp
      have hp7 : (7 : ℕ) ≤ p := hpr p hp
      have hpc : (7 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp7
      simpa [one_div] using (one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 7) hpc)
    calc (∑ p ∈ s.primeFactors, (p : ℚ)⁻¹)
        ≤ ∑ p ∈ s.primeFactors, (1 / 7 : ℚ) := Finset.sum_le_sum hterm
      _ = (s.primeFactors.card : ℚ) * (1 / 7) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_eq : (∑ p ∈ s.primeFactors, (p : ℚ)⁻¹)
      = (23 * (s : ℚ) - 9) / (10 * (s : ℚ)) := by
    have hden : (10 : ℚ) * (s : ℚ) ≠ 0 := by
      have := hsQ; positivity
    rw [eq_div_iff hden]
    rw [mul_comm]
    linarith [hrecip]
  rw [hsum_eq] at hbound
  have hpos : (0 : ℚ) < 10 * (s : ℚ) := by
    have := hsQ; positivity
  have hb2 : 23 * (s : ℚ) - 9 ≤ ((s.primeFactors.card : ℚ) * (1 / 7)) * (10 * (s : ℚ)) :=
    (div_le_iff₀ hpos).mp hbound
  by_contra hlt
  have hcard16 : s.primeFactors.card ≤ 16 := by omega
  have hcardQ : (s.primeFactors.card : ℚ) ≤ 16 := by exact_mod_cast hcard16
  have hright : ((s.primeFactors.card : ℚ) * (1 / 7)) * (10 * (s : ℚ))
      ≤ (16 : ℚ) * (1 / 7) * (10 * (s : ℚ)) := by
    have h0s : (0 : ℚ) ≤ 10 * (s : ℚ) := by positivity
    nlinarith [hcardQ, h0s]
  have hle : 23 * (s : ℚ) - 9 ≤ (16 : ℚ) * (1 / 7) * (10 * (s : ℚ)) := le_trans hb2 hright
  have hs63Q : (s : ℚ) ≤ 63 := by nlinarith [hle, hsQ]
  have hs63 : s ≤ 63 := by exact_mod_cast hs63Q
  omega
