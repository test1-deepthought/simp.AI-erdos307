theorem not_cycle_235p_p_residue_seven_cases :
    ¬ (∀ (p r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
        (hr : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 ∨ r = 31)
        (hdvd : r ∣ 930 * p + 900),
        p % r = (r - 900 % r) % r ∨ p % r = 0) := by
  intro h
  have hc := h 53 7 (by norm_num) (by norm_num) (Or.inl rfl) (by norm_num)
  norm_num at hc
