-- structure placeholder removed below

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

-- simp.AI include begin: four_not_dvd_of_squarefree sha256=fee35c253a94b2f0597a5436605faa17b9eb744e4d1dce7ea396fbe2969d1db1
theorem four_not_dvd_of_squarefree (M : ℕ) (hsq : Squarefree M) : ¬ (4 ∣ M) := by
  intro h
  have h2 : (2 : ℕ) * 2 ∣ M := by simpa using h
  have hu : IsUnit (2 : ℕ) := hsq 2 h2
  have h3 : (2 : ℕ) = 1 := by simpa using hu
  omega
-- simp.AI include end: four_not_dvd_of_squarefree

theorem cycle_card_ge_three_and_not_two (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    M.primeFactors.card ≠ 1 ∧ N.primeFactors.card ≠ 1 ∧ M ≠ 2 ∧ N ≠ 2 ∧ ¬ (4 ∣ M) ∧ ¬ (4 ∣ N) := by
  have hcM : 2 ≤ M.primeFactors.card := cycle_side_card_ge_two M N hM hN hsqM hMN
  have hcN : 2 ≤ N.primeFactors.card := cycle_side_card_ge_two N M hN hM hsqN hNM
  have hM2 : M ≠ 2 := by
    intro h
    subst h
    have hpf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
    have hsum : (∑ p ∈ (2 : ℕ).primeFactors, 2 / p) = 1 := by rw [hpf]; simp
    rw [hsum] at hMN
    omega
  have hN2 : N ≠ 2 := by
    intro h
    subst h
    have hpf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
    have hsum : (∑ q ∈ (2 : ℕ).primeFactors, 2 / q) = 1 := by rw [hpf]; simp
    rw [hsum] at hNM
    omega
  refine ⟨?_, ?_, hM2, hN2, four_not_dvd_of_squarefree M hsqM, four_not_dvd_of_squarefree N hsqN⟩
  · omega
  · omega
