import Mathlib

theorem not_cycle_det_quotient_positive :
    ¬ (∀ (M N r s u v : ℕ), 2 ≤ M → 2 ≤ N → 1 ≤ r → 1 ≤ s →
        r * N = M + r ^ 2 * u → s * M = N + s ^ 2 * v → 1 < r * s →
        1 ≤ u ∧ 1 ≤ v) := by
  intro h
  have hc := h 4 2 2 1 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  omega
