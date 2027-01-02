import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1
theorem cycle_side_card_ge_two_b (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M)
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

theorem squarefree_derivative_cycle_exists_least_prime_split :
    (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M) ↔
    (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M ∧
      N.primeFactors.card = 2) ∨
    (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M ∧
      3 ≤ N.primeFactors.card) := by
  constructor
  · rintro ⟨M, N, hM, hN, hcop, hsqM, hsqN, hMN, hNM⟩
    have hcard : 2 ≤ N.primeFactors.card := cycle_side_card_ge_two_b N M hN hM hsqN hNM
    rcases Nat.lt_or_ge N.primeFactors.card 3 with h | h
    · exact Or.inl ⟨M, N, hM, hN, hcop, hsqM, hsqN, hMN, hNM, by omega⟩
    · exact Or.inr ⟨M, N, hM, hN, hcop, hsqM, hsqN, hMN, hNM, h⟩
  · rintro (⟨M, N, hM, hN, hcop, hsqM, hsqN, hMN, hNM, _⟩ | ⟨M, N, hM, hN, hcop, hsqM, hsqN, hMN, hNM, _⟩)
    · exact ⟨M, N, hM, hN, hcop, hsqM, hsqN, hMN, hNM⟩
    · exact ⟨M, N, hM, hN, hcop, hsqM, hsqN, hMN, hNM⟩

set_option autoImplicit false in
theorem simp_cert_41fd1352bd4e04a09d7436dd : ((¬ (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M ∧ N.primeFactors.card = 2)) ∧ (¬ (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M ∧ 3 ≤ N.primeFactors.card))) → (¬ (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M)) := by
  intro h
  have h1 : ¬ (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M ∧ N.primeFactors.card = 2) := h.1
  have h2 : ¬ (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M ∧ 3 ≤ N.primeFactors.card) := h.2
  intro h
  rcases squarefree_derivative_cycle_exists_least_prime_split.mp h with h' | h'
  · exact h1 h'
  · exact h2 h'
