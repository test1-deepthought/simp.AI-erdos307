
theorem q_not_dvd_41q42 (q : ℕ) (hq : Nat.Prime q) (hq11 : 11 ≤ q) :
    ¬ (q ∣ 41 * q + 42) := by
  intro h
  obtain ⟨k, hk⟩ := h
  have hk41 : 41 ≤ k := by nlinarith [hq.two_le]
  have h42 : q * (k - 41) = 42 := by
    have hsub := Nat.sub_add_cancel hk41
    nlinarith [hk, hsub]
  -- q divides 42
  set k' := k - 41 with hk'def
  have hk' : q * k' = 42 := by rw [hk'def]; exact h42
  have hk'pos : 1 ≤ k' := by
    rcases Nat.eq_zero_or_pos k' with h0 | hpos
    · rw [h0, mul_zero] at hk'
      omega
    · exact hpos
  have hk'3 : k' ≤ 3 := by nlinarith
  interval_cases k'
  · rw [mul_one] at hk'
    have : q = 42 := by omega
    rw [this] at hq
    norm_num at hq
  · rw [mul_two] at hk'
    have : q = 21 := by omega
    rw [this] at hq
    norm_num at hq
  · have : q = 14 := by omega
    rw [this] at hq
    norm_num at hq

