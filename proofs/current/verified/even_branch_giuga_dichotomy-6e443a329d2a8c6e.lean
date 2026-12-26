import Mathlib

-- simp.AI include begin: cycle_even_two_element_reduction sha256=0d229d4555fff8240514407277d82e7fe9ad28c97d6aca75a86f125c649f3cd7
-- placeholder-free assembly: dependency first, then the target statement

-- simp.AI include begin: two_element_side_even_form sha256=d74f0bc7d8158488448a44cad148829024970e1b7cbc42a08f0ededcdf82976c
theorem two_element_side_even_form (N : ℕ) (h2 : 2 ∈ N.primeFactors)
    (hcard : N.primeFactors.card = 2) (hsq : Squarefree N) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ N = 2 * p ∧ (∑ q ∈ N.primeFactors, N / q) = p + 2 := by
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
  have hprod : N = ∏ q ∈ N.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hmem : (2 : ℕ) = a ∨ (2 : ℕ) = b := by
    have h := h2
    rw [hset] at h
    simpa using h
  rcases hmem with ha | hb
  · have hset' : N.primeFactors = ({2, b} : Finset ℕ) := by rw [hset, ← ha]
    have h2b : (2 : ℕ) ≠ b := by
      intro h
      exact hab (ha.symm.trans h)
    have hp : Nat.Prime b := Nat.prime_of_mem_primeFactors (by rw [hset']; simp)
    have hNb : N = 2 * b := by rw [hprod, hset', Finset.prod_pair h2b]
    have hsum : (∑ q ∈ N.primeFactors, N / q) = b + 2 := by
      rw [hset', Finset.sum_pair h2b, hNb]
      have h1 : 2 * b / 2 = b := Nat.mul_div_right b (show 0 < 2 by norm_num)
      have h2' : 2 * b / b = 2 := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_right 2 hp.pos
      rw [h1, h2']
    exact ⟨b, hp, Ne.symm h2b, hNb, hsum⟩
  · have hset' : N.primeFactors = ({a, 2} : Finset ℕ) := by rw [hset, ← hb]
    have ha2 : a ≠ 2 := by
      intro h
      exact hab (h.trans hb)
    have hp : Nat.Prime a := Nat.prime_of_mem_primeFactors (by rw [hset']; simp)
    have hNa : N = 2 * a := by
      rw [hprod, hset', Finset.prod_pair ha2, Nat.mul_comm]
    have hsum : (∑ q ∈ N.primeFactors, N / q) = a + 2 := by
      rw [hset', Finset.sum_pair ha2, hNa]
      have h1 : 2 * a / a = 2 := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_right 2 hp.pos
      have h2' : 2 * a / 2 = a := Nat.mul_div_right a (show 0 < 2 by norm_num)
      rw [h1, h2']
      omega
    exact ⟨a, hp, ha2, hNa, hsum⟩
-- simp.AI include end: two_element_side_even_form
theorem cycle_even_two_element_reduction (M N : ℕ)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hsqN : Squarefree N) (hmem : 2 ∈ N.primeFactors)
    (hcard : N.primeFactors.card = 2) :
    ∃ p : ℕ, Nat.Prime p ∧ N = 2 * p ∧ M = p + 2 ∧
      (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4 := by
  obtain ⟨p, hp, _hp2, hNp, hD⟩ := two_element_side_even_form N hmem hcard hsqN
  have hMp : M = p + 2 := by rw [← hNM, hD]
  refine ⟨p, hp, hNp, hMp, ?_⟩
  rw [hMN, hNp, hMp]
  omega
-- simp.AI include end: cycle_even_two_element_reduction

theorem even_branch_giuga_dichotomy (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) (h2N : 2 ∣ N) :
    ∃ p : ℕ, Nat.Prime p ∧ N = 2 * p ∧ M = p + 2 ∧
      (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4 := by
  have hmem : (2 : ℕ) ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2N, by omega⟩
  exact cycle_even_two_element_reduction M N hMN hNM hsqN hmem hcardN
