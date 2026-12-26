theorem not_cycle_coupled_quotient_dvd :
    ¬ (∀ (M N r s u v N' : ℕ), r * N = M + r ^ 2 * u → s * M = N + s ^ 2 * v →
      N = s * N' → s ∣ r ^ 2 * u + N') := by
  intro h
  have h0 := h 0 0 1 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  simp at h0
