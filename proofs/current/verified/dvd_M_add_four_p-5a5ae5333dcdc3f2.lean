theorem dvd_M_add_four_p (M p : ℕ) (hd : p ∣ M) (h : p ∣ M / p + 4) : p ^ 2 ∣ M + 4 * p := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hm : p * (M / p) = M := Nat.mul_div_cancel' hd
  calc M + 4 * p = p * (M / p) + 4 * p := by rw [hm]
    _ = p * (M / p + 4) := by ring
    _ = p * (p * k) := by rw [hk]
    _ = p ^ 2 * k := by ring
