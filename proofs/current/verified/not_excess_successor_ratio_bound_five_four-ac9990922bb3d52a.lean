import Mathlib

/-! ## Refutation of the pending ratio bound `excess_successor_ratio_bound_five_four`

At `M = 210` (squarefree, reciprocal sum `247/210 > 1`, successor `D(210) = 247 = 13·19`
squarefree with 2 prime factors both at least 5) the asserted inequality
`5·247 < 4·210` is false (`1235 > 840`). This is the same obstruction isolated by
`not_excess_ratio_bound_iff`: under reciprocal excess `D(M) = M·S(M) > M`, so no
hypothesis `5·D(M) < 4·M` is ever satisfiable. -/

theorem not_excess_successor_ratio_bound_five_four :
    ¬ (∀ (M : ℕ), 2 ≤ M → Squarefree M →
      (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ →
      Squarefree (∑ p ∈ M.primeFactors, M / p) →
      (∑ p ∈ M.primeFactors, M / p).primeFactors.card ≤ 4 →
      (∀ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors, 5 ≤ q) →
      (5 : ℚ) * ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) < 4 * (M : ℚ)) := by
  intro h
  have hpf210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
    rw [← Nat.toFinset_factors]
    simp
  have hpf247 : (247 : ℕ).primeFactors = {13, 19} := by
    rw [← Nat.toFinset_factors]
    simp
  have hp7 : Nat.Prime 7 := by norm_num
  have hp2 : Nat.Prime 2 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hsq35 : Squarefree (5 * 7) := by
    rw [Nat.squarefree_mul_iff]
    exact ⟨by decide, hp5.prime.squarefree, hp7.prime.squarefree⟩
  have hsq105 : Squarefree (3 * (5 * 7)) := by
    rw [Nat.squarefree_mul_iff]
    exact ⟨by decide, hp3.prime.squarefree, hsq35⟩
  have hsq210 : Squarefree 210 := by
    rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num]
    rw [Nat.squarefree_mul_iff]
    exact ⟨by decide, hp2.prime.squarefree, hsq105⟩
  have hp13 : Nat.Prime 13 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hsq247 : Squarefree 247 := by
    rw [show (247 : ℕ) = 13 * 19 by norm_num]
    rw [Nat.squarefree_mul_iff]
    exact ⟨by decide, hp13.prime.squarefree, hp19.prime.squarefree⟩
  have hsum : (∑ q ∈ (210 : ℕ).primeFactors, 210 / q) = 247 := by
    rw [hpf210]
    decide
  have hsqN : Squarefree (∑ p ∈ (210 : ℕ).primeFactors, 210 / p) := by
    rw [hsum]
    exact hsq247
  have hval : (∑ p ∈ ({2, 3, 5, 7} : Finset ℕ), (p : ℚ)⁻¹) = 247 / 210 := by
    rw [show ({2, 3, 5, 7} : Finset ℕ) = insert 2 (insert 3 (insert 5 {7})) from rfl]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide)]
    simp only [Finset.sum_singleton]
    norm_num
  have hS : (1 : ℚ) < ∑ p ∈ (210 : ℕ).primeFactors, (p : ℚ)⁻¹ := by
    rw [hpf210, hval]
    norm_num
  have hcard : (∑ p ∈ (210 : ℕ).primeFactors, 210 / p).primeFactors.card ≤ 4 := by
    rw [hsum, hpf247]
    decide
  have hmin : ∀ q ∈ (∑ p ∈ (210 : ℕ).primeFactors, 210 / p).primeFactors, 5 ≤ q := by
    rw [hsum, hpf247]
    decide
  have hbad := h 210 (by norm_num) hsq210 hS hsqN hcard hmin
  rw [hsum] at hbad
  norm_num at hbad
