theorem cycle_41q42_q_mod_five (q N : ℕ) (hN : N = 41 * q + 42) (h5 : 5 ∣ N) : Nat.ModEq 5 q 3 := by
  obtain ⟨a, ha⟩ := h5
  rw [hN] at ha
  rw [Nat.ModEq]
  omega
