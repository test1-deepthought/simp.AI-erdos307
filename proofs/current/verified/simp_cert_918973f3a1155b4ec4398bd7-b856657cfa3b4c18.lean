import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1
theorem cycle_card_two_side_giuga_branch
    (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (h2 : 2 ∈ N.primeFactors) (hcard : N.primeFactors.card = 2) :
    ∃ q : ℕ, Nat.Prime q ∧ q ≠ 2 ∧ N = 2 * q ∧ M = q + 2 ∧
      Odd M ∧ Nat.Prime (M - 2) ∧
      (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4 := by
  have herase : (N.primeFactors.erase 2).card = 1 := by
    rw [Finset.card_erase_of_mem h2, hcard]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp herase
  have hfac : N.primeFactors = insert 2 {q} := by
    rw [← Finset.insert_erase h2, hq]
  have hqmem : q ∈ N.primeFactors := by rw [hfac]; simp
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hqmem
  have hqne : q ≠ 2 := by
    have hmem : q ∈ N.primeFactors.erase 2 := by rw [hq]; simp
    exact (Finset.mem_erase.mp hmem).1
  have h2q : (2 : ℕ) ≠ q := Ne.symm hqne
  have hNq : N = 2 * q := by
    have h := Nat.prod_primeFactors_of_squarefree hsqN
    rw [hfac] at h
    simp [h2q] at h
    exact h.symm
  have hMsum : M = N / 2 + N / q := by
    rw [← hNM]
    rw [hfac, Finset.sum_insert (by simp [h2q]), Finset.sum_singleton]
  have hdiv1 : N / 2 = q := by
    rw [hNq]; exact Nat.mul_div_cancel_left q (by norm_num)
  have hdiv2 : N / q = 2 := by
    rw [hNq]; exact Nat.mul_div_left 2 hqprime.pos
  have hMq : M = q + 2 := by
    rw [hMsum, hdiv1, hdiv2]
  have hoddq : Odd q := hqprime.odd_of_ne_two hqne
  have hoddM : Odd M := by
    obtain ⟨k, hk⟩ := hoddq
    rw [hMq]
    exact ⟨k + 1, by omega⟩
  have hsub : M - 2 = q := by omega
  refine ⟨q, hqprime, hqne, hNq, hMq, hoddM, ?_, ?_⟩
  · rw [hsub]; exact hqprime
  · rw [hMN, hNq, hMq]; omega

set_option autoImplicit false in
theorem simp_cert_918973f3a1155b4ec4398bd7 : ((¬ (∃ M : ℕ, 2 ≤ M ∧ Odd M ∧ Squarefree M ∧ Nat.Prime (M - 2) ∧
       (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)) ∧ (¬ (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M ∧ N.primeFactors.card = 2 ∧ ∀ q ∈ N.primeFactors, q ≠ 2))) → (¬ (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M ∧ N.primeFactors.card = 2)) := by
  intro h
  have h1 : ¬ (∃ M : ℕ, 2 ≤ M ∧ Odd M ∧ Squarefree M ∧ Nat.Prime (M - 2) ∧
       (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) := h.1
  have h2 : ¬ (∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M ∧ N.primeFactors.card = 2 ∧ ∀ q ∈ N.primeFactors, q ≠ 2) := h.2
  intro h
  obtain ⟨M, N, hM, hN, hcop, hsqM, hsqN, hMN, hNM, hcard⟩ := h
  by_cases htwo : 2 ∈ N.primeFactors
  · obtain ⟨q, hq, hq2, hNq, hMq, hodd, hp, hderiv⟩ :=
      cycle_card_two_side_giuga_branch M N hM hN hcop hsqM hsqN hMN hNM htwo hcard
    exact h1 ⟨M, hM, hodd, hsqM, hp, hderiv⟩
  · exact h2 ⟨M, N, hM, hN, hcop, hsqM, hsqN, hMN, hNM, hcard, fun q hq hqe => htwo (hqe ▸ hq)⟩
