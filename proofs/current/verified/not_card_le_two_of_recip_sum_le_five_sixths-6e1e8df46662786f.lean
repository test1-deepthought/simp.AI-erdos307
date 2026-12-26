import Mathlib

-- 105 = 3 * 5 * 7 is squarefree with three prime factors and reciprocal sum
-- 1/3 + 1/5 + 1/7 = 71/105 < 5/6, so an upper reciprocal bound of 5/6 does not
-- force at most two prime factors.
theorem not_card_le_two_of_recip_sum_le_five_sixths :
    ¬ (∀ N : ℕ, 2 ≤ N → Squarefree N →
        (∑ p ∈ N.primeFactors, (p : ℚ)⁻¹) ≤ 5 / 6 → N.primeFactors.card ≤ 2) := by
  intro h
  have hpf : (105 : ℕ).primeFactors = {3, 5, 7} := by
    rw [← Nat.toFinset_factors]
    simp
  have hsq : Squarefree 105 := by
    have e : (105 : ℕ) = 3 * (5 * 7) := by norm_num
    rw [e]
    refine (Nat.squarefree_mul (by decide)).mpr ⟨?_, ?_⟩
    · exact (by norm_num : Nat.Prime 3).squarefree
    · refine (Nat.squarefree_mul (by decide)).mpr ⟨?_, ?_⟩
      · exact (by norm_num : Nat.Prime 5).squarefree
      · exact (by norm_num : Nat.Prime 7).squarefree
  have hsum : (∑ p ∈ (105 : ℕ).primeFactors, (p : ℚ)⁻¹) ≤ 5 / 6 := by
    rw [hpf]
    have h1 : (∑ p ∈ ({3, 5, 7} : Finset ℕ), (p : ℚ)⁻¹) = 1 / 3 + 1 / 5 + 1 / 7 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num
    rw [h1]
    norm_num
  have hcard : (105 : ℕ).primeFactors.card = 3 := by
    rw [hpf]
    decide
  have hle := h 105 (by norm_num) hsq hsum
  omega
