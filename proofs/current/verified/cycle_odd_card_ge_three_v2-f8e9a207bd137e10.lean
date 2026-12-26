import Mathlib

-- simp.AI include begin: cycle_odd_factor_counts sha256=f979ace261d3a5a2758b3c99d62ee274155c26e857dc359b447a9b0d06f9a4cb
theorem odd_sum_div_odd_iff_card (N : ℕ) (hN : Odd N) :
    Odd (∑ q ∈ N.primeFactors, N / q) ↔ Odd N.primeFactors.card := by
  have hfilter : N.primeFactors.filter (fun q => Odd (N / q)) = N.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
    exact (Nat.odd_mul.mp hoddmul).2
  have h := Finset.odd_sum_iff_odd_card_odd (s := N.primeFactors) (f := fun q => N / q)
  simpa [hfilter] using h

theorem cycle_odd_factor_counts (M N : ℕ) (hM : Odd M) (hN : Odd N)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q)
    (hNM : M = ∑ q ∈ N.primeFactors, N / q) :
    Odd M.primeFactors.card ∧ Odd N.primeFactors.card := by
  constructor
  · apply (odd_sum_div_odd_iff_card M hM).mp
    rw [← hMN]
    exact hN
  · apply (odd_sum_div_odd_iff_card N hN).mp
    rw [← hNM]
    exact hM
-- simp.AI include end: cycle_odd_factor_counts

-- simp.AI include begin: cycle_side_card_ge_two sha256=699c252bcfedecbeceafe01bb5ae62f75e955216a7cf4d3776e0e437a9d1c60c
theorem cycle_side_card_ge_two (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    2 ≤ M.primeFactors.card := by
  by_contra hlt
  have hpos : 1 ≤ M.primeFactors.card := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
  have hcard : M.primeFactors.card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hprod : M = p := by
    have h := Nat.prod_primeFactors_of_squarefree hsqM
    rw [hp, Finset.prod_singleton] at h
    exact h.symm
  have hp' : Nat.Prime p := by
    have hmem : p ∈ M.primeFactors := by rw [hp]; simp
    exact Nat.prime_of_mem_primeFactors hmem
  have hsum : (∑ q ∈ M.primeFactors, M / q) = 1 := by
    rw [hp, Finset.sum_singleton, hprod]
    exact Nat.div_self hp'.pos
  omega
-- simp.AI include end: cycle_side_card_ge_two

theorem cycle_odd_card_ge_three_v2 (M N : ℕ) (hM2 : 2 ≤ M) (hN2 : 2 ≤ N) (hM : Odd M)
    (hN : Odd N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    3 ≤ M.primeFactors.card ∧ 3 ≤ N.primeFactors.card := by
  have hc := cycle_odd_factor_counts M N hM hN hMN.symm hNM.symm
  have hMag := cycle_side_card_ge_two M N hM2 hN2 hsqM hMN
  have hNag := cycle_side_card_ge_two N M hN2 hM2 hsqN hNM
  constructor
  · rcases hc.1 with ⟨k, hk⟩
    omega
  · rcases hc.2 with ⟨k, hk⟩
    omega
