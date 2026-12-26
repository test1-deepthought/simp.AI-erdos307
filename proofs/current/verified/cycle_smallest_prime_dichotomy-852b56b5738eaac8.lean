import Mathlib

-- simp.AI include begin: no_cycle_smallest_prime_split sha256=074afb3fb934e15cf6122b1fc2f128f8fb2d7128198a0521005bb5dee152eb18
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
theorem no_cycle_smallest_prime_split (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M.primeFactors.card = 2 ∨ 3 ≤ M.primeFactors.card := by
  have h2 : 2 ≤ M.primeFactors.card := cycle_side_card_ge_two M N hM hN hsqM hMN
  omega
-- simp.AI include end: no_cycle_smallest_prime_split
theorem cycle_smallest_prime_dichotomy (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M.primeFactors.card = 2 ∨ 3 ≤ M.primeFactors.card :=
  no_cycle_smallest_prime_split M N hM hN hcop hsqM hsqN hMN hNM
