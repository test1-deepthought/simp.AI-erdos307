theorem not_two_element_side_odd_branch_aux :
    ¬ (∀ q1 q2 : ℕ, q1.Prime → q2.Prime → Odd q1 → Odd q2 → q1 ≠ q2 →
        q1 ^ 2 * q2 ^ 2 ∣ (q1 * q2 + (q1 + q2) ^ 2) ^ 2) := by
  intro h
  have h1 := h 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1