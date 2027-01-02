theorem not_giuga_branch_mod_four_class_count :
    ¬ (∀ M : ℕ, Odd M → (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4 →
      (M.primeFactors.card + 2 * (M.primeFactors.filter (fun p => (M / p) % 4 = 3)).card) % 4 = 2) := by
  intro hall
  have h1 := hall 1 ⟨0, rfl⟩ (by simp)
  have hc : (1 : ℕ).primeFactors.card = 0 := by simp
  have hf : (1 : ℕ).primeFactors.filter (fun p => (1 / p) % 4 = 3) = ∅ := by simp
  rw [hc, hf] at h1
  simp at h1
