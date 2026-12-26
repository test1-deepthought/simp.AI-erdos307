theorem not_cycle_quotient_coupled_bounds :
    ¬ (∀ (M N r s u v : ℕ), 2 ≤ M → 2 ≤ N → 1 ≤ r → 1 ≤ s →
      r * N = M + r ^ 2 * u → s * M = N + s ^ 2 * v →
      ((r * s - 1) * N = s ^ 2 * v + s * r ^ 2 * u ∧
        r * s - 1 ≤ s ^ 2 * v + s * r ^ 2 * u ∧ 1 ≤ u ∧ 1 ≤ v)) := by
  intro h
  have h0 := h 2 2 1 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  simp at h0
