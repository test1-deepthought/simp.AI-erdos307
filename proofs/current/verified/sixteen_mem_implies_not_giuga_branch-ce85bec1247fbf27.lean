import Mathlib

-- dependencies staged below

-- simp.AI include begin: giuga_branch_to_two_element_cycle sha256=935e36ec6ec2ec135d26c95f963ae7cdb4b0d142e0d125ee47ca4005c1bf80e4
theorem giuga_branch_to_two_element_cycle (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (hsq : Squarefree M) (hp : Nat.Prime (M - 2))
    (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    ∃ N : ℕ, 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧
      (∑ q ∈ N.primeFactors, N / q) = M ∧
      N.primeFactors.card = 2 ∧ 2 ∈ N.primeFactors := by
  obtain ⟨k, hk⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  set q := M - 2 with hqdef
  have hqval : q = 2 * (k - 1) + 1 := by omega
  have hMq : M = q + 2 := by omega
  have hqodd : Odd q := ⟨k - 1, hqval⟩
  have hp' : Nat.Prime q := by rw [hqdef]; exact hp
  have hqne : q ≠ 2 := by omega
  have hcop2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hqodd
  have hq2le : 2 ≤ q := hp'.two_le
  have hpf : (2 * q).primeFactors = {2, q} := by
    have hp2 : Nat.Prime 2 := by norm_num
    rw [Nat.Coprime.primeFactors_mul hcop2q, Nat.Prime.primeFactors hp',
      Nat.Prime.primeFactors hp2]
    simp
  refine ⟨2 * q, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMq, Nat.coprime_mul_iff_right]
    constructor
    · rw [Nat.coprime_two_right]
      exact ⟨k, by omega⟩
    · rw [show q + 2 = 2 + q by omega, Nat.coprime_add_self_left]
      exact hcop2q
  · rw [Nat.squarefree_mul hcop2q]
    exact ⟨Nat.squarefree_two, hp'.squarefree⟩
  · rw [h, hMq]
    omega
  · rw [hpf, Finset.sum_pair (Ne.symm hqne)]
    have hd1 : (2 * q) / 2 = q := Nat.mul_div_right q (by norm_num)
    have hd2 : (2 * q) / q = 2 := Nat.mul_div_cancel 2 (by omega)
    rw [hd1, hd2]
    omega
  · rw [hpf, Finset.card_pair (Ne.symm hqne)]
  · rw [hpf]
    simp
-- simp.AI include end: giuga_branch_to_two_element_cycle

-- simp.AI include begin: cycle_card_two_side_giuga_branch sha256=2a7830e4d8658976d2b4d4cfd2f652ccc10dccdccd97c220e6af467dbb54bebe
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
-- simp.AI include end: cycle_card_two_side_giuga_branch

theorem sixteen_statement_iff_not_giuga_branch :
    ((∀ M N : ℕ, 2 ≤ M → 2 ≤ N → Nat.Coprime M N → Squarefree M → Squarefree N →
      (∑ p ∈ M.primeFactors, M / p) = N →
      (∑ q ∈ N.primeFactors, N / q) = M →
      N.primeFactors.card = 2 → ∀ q ∈ N.primeFactors, q = 2 → False) ↔
    ¬ (∃ M : ℕ, 2 ≤ M ∧ Odd M ∧ Squarefree M ∧ Nat.Prime (M - 2) ∧
        (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)) := by
  constructor
  · intro S
    rintro ⟨M, hM, hodd, hsq, hp, hsum⟩
    obtain ⟨N, h2N, hcop, hsqN, hMN, hNM, hcard, h2mem⟩ :=
      giuga_branch_to_two_element_cycle M hM hodd hsq hp hsum
    exact S M N hM h2N hcop hsq hsqN hMN hNM hcard 2 h2mem rfl
  · intro hneg M N hM hN hcop hsqM hsqN hMN hNM hcard q hq hq2
    have h2mem : 2 ∈ N.primeFactors := by rw [← hq2]; exact hq
    obtain ⟨r, hrp, hrne, hN2r, hMr, hOddM, hPrime, hsum⟩ :=
      cycle_card_two_side_giuga_branch M N hM hN hcop hsqM hsqN hMN hNM h2mem hcard
    exact hneg ⟨M, hM, hOddM, hsqM, hPrime, hsum⟩

theorem sixteen_mem_implies_not_giuga_branch :
    (∀ M N : ℕ, 2 ≤ M → 2 ≤ N → Nat.Coprime M N → Squarefree M → Squarefree N →
      (∑ p ∈ M.primeFactors, M / p) = N →
      (∑ q ∈ N.primeFactors, N / q) = M →
      N.primeFactors.card = 2 → ∀ q ∈ N.primeFactors, q = 2 → False) →
    ¬ (∃ M : ℕ, 2 ≤ M ∧ Odd M ∧ Squarefree M ∧ Nat.Prime (M - 2) ∧
        (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) := by
  intro S
  exact sixteen_statement_iff_not_giuga_branch.mp S
