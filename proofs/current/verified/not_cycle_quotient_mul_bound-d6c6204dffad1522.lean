
theorem not_cycle_quotient_mul_bound :
    ¬ (∀ (M N r k : ℕ), 2 ≤ M → Squarefree M → r ∈ M.primeFactors →
      (∀ p ∈ M.primeFactors, r ≤ p) → M.primeFactors.card = k →
      (∑ p ∈ M.primeFactors, M / p) = N →
      r ^ k ≤ M ∧ ∃ t : ℕ, N = M / r + r * t ∧ r ^ (k - 1) ≤ t) := by
  intro h
  have hpf385 : (385 : ℕ).primeFactors = ({5, 7, 11} : Finset ℕ) := by
    have e1 : (385 : ℕ) = 5 * (7 * 11) := by norm_num
    rw [e1, Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
    rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 7)]
    rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 11)]
    decide
  have hsq : Squarefree (385 : ℕ) := by
    have e1 : (385 : ℕ) = 5 * (7 * 11) := by norm_num
    rw [e1, Nat.squarefree_mul (by norm_num : Nat.Coprime 5 (7 * 11))]
    refine ⟨(by norm_num : Nat.Prime 5).squarefree, ?_⟩
    rw [Nat.squarefree_mul (by norm_num : Nat.Coprime 7 11)]
    exact ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩
  have hmem : (5 : ℕ) ∈ (385 : ℕ).primeFactors := by rw [hpf385]; decide
  have hmin : ∀ p ∈ (385 : ℕ).primeFactors, 5 ≤ p := by
    rw [hpf385]
    intro p hp
    simp at hp
    omega
  have hcard : (385 : ℕ).primeFactors.card = 3 := by rw [hpf385]; decide
  have hsum : (∑ p ∈ (385 : ℕ).primeFactors, 385 / p) = 167 := by
    rw [hpf385]
    decide
  obtain ⟨-, t, ht1, ht2⟩ := h 385 167 5 3 (by norm_num) hsq hmem hmin hcard hsum
  norm_num at ht1 ht2
  omega
