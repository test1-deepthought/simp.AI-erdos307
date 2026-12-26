import Mathlib


-- simp.AI include begin: no_two_element_side_both_card_two sha256=5dbfa2e5237af0882842ec4a9689925a2595bccc24aa5287d6fba5f0a9e83fe5
theorem no_two_element_side_both_card_two (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) (hcardM : M.primeFactors.card = 2) : False := by
  have hsideN : ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 ≠ q2 ∧
      N = q1 * q2 ∧ M = q1 + q2 := by
    obtain ⟨q1, q2, hne, hset⟩ := Finset.card_eq_two.mp hcardN
    have hq1mem : q1 ∈ N.primeFactors := by rw [hset]; simp
    have hq2mem : q2 ∈ N.primeFactors := by rw [hset]; simp
    have hq1' : Nat.Prime q1 := Nat.prime_of_mem_primeFactors hq1mem
    have hq2' : Nat.Prime q2 := Nat.prime_of_mem_primeFactors hq2mem
    have hprod : N = q1 * q2 := by
      have h := Nat.prod_primeFactors_of_squarefree hsqN
      rw [hset, Finset.prod_pair hne] at h
      simpa using h.symm
    have hdiv1 : N / q1 = q2 := by rw [hprod, Nat.mul_div_cancel_left q2 hq1'.pos]
    have hdiv2 : N / q2 = q1 := by rw [hprod, mul_comm, Nat.mul_div_cancel_left q1 hq2'.pos]
    have hsum : (∑ r ∈ N.primeFactors, N / r) = q1 + q2 := by
      rw [hset, Finset.sum_pair hne, hdiv1, hdiv2, add_comm]
    exact ⟨q1, q2, hq1', hq2', hne, hprod, by rw [← hsum]; exact hNM.symm⟩
  have hsideM : ∃ p1 p2 : ℕ, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 ≠ p2 ∧
      M = p1 * p2 ∧ N = p1 + p2 := by
    obtain ⟨p1, p2, hne, hset⟩ := Finset.card_eq_two.mp hcardM
    have hp1mem : p1 ∈ M.primeFactors := by rw [hset]; simp
    have hp2mem : p2 ∈ M.primeFactors := by rw [hset]; simp
    have hp1' : Nat.Prime p1 := Nat.prime_of_mem_primeFactors hp1mem
    have hp2' : Nat.Prime p2 := Nat.prime_of_mem_primeFactors hp2mem
    have hprod : M = p1 * p2 := by
      have h := Nat.prod_primeFactors_of_squarefree hsqM
      rw [hset, Finset.prod_pair hne] at h
      simpa using h.symm
    have hdiv1 : M / p1 = p2 := by rw [hprod, Nat.mul_div_cancel_left p2 hp1'.pos]
    have hdiv2 : M / p2 = p1 := by rw [hprod, mul_comm, Nat.mul_div_cancel_left p1 hp2'.pos]
    have hsum : (∑ r ∈ M.primeFactors, M / r) = p1 + p2 := by
      rw [hset, Finset.sum_pair hne, hdiv1, hdiv2, add_comm]
    exact ⟨p1, p2, hp1', hp2', hne, hprod, by rw [← hsum]; exact hMN.symm⟩
  obtain ⟨q1, q2, hq1, hq2, hqne, hNfac, hMsum⟩ := hsideN
  obtain ⟨p1, p2, hp1, hp2, hpne, hMfac, hNsum⟩ := hsideM
  have hle1 : p1 + p2 ≤ p1 * p2 := by nlinarith [hp1.two_le, hp2.two_le]
  have hkey : q1 * q2 ≤ q1 + q2 := by
    calc q1 * q2 = N := by rw [hNfac]
      _ = p1 + p2 := hNsum
      _ ≤ p1 * p2 := hle1
      _ = M := by rw [hMfac]
      _ = q1 + q2 := hMsum
  have hq1p : 2 ≤ q1 := hq1.two_le
  have hq2p : 2 ≤ q2 := hq2.two_le
  have hprod_ge : q1 + q2 ≤ q1 * q2 := by nlinarith [hq1p, hq2p]
  have heq : q1 * q2 = q1 + q2 := le_antisymm hkey hprod_ge
  have hq1le : q1 ≤ 2 := by nlinarith [heq, hq1p, hq2p]
  have hq1eq : q1 = 2 := by omega
  subst hq1eq
  omega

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
-- simp.AI include end: no_two_element_side_both_card_two

theorem two_element_side_card_ne_two (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) : M.primeFactors.card ≠ 2 := by
  intro hcardM
  exact no_two_element_side_both_card_two M N hM hN hsqM hsqN hMN hNM hcardN hcardM
