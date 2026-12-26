theorem cycle_41q42_q_mod_five (q N : ℕ) (hN : N = 41 * q + 42) (h5 : 5 ∣ N) : Nat.ModEq 5 q 3 := by
  obtain ⟨a, ha⟩ := h5
  rw [hN] at ha
  rw [Nat.ModEq]
  omega

theorem cycle_41q42_cofactor_branch (q N : ℕ) (hN : N = 41 * q + 42) (h5 : 5 ∣ N) (hcong : 5 ∣ 42 * q - N / 5) : Nat.ModEq 25 (169 * q) 42 ∧ Nat.ModEq 5 q 3 := by
  obtain ⟨a, rfl⟩ := h5
  obtain ⟨b, hb⟩ := hcong
  have hdiv : (5 * a) / 5 = a := by omega
  rw [hdiv] at hb
  have hN' : 5 * a = 41 * q + 42 := hN
  have hsub : a ≤ 42 * q := by omega
  have e1 : 5 * (42 * q - a) = 25 * b := by
    have h3 : 5 * (42 * q - a) = 5 * (5 * b) := by rw [hb]
    rw [h3]; ring
  have e2 : 5 * (42 * q) = 210 * q := by ring
  have e3 : 5 * (42 * q - a) = 210 * q - 5 * a := by
    rw [Nat.mul_sub_left_distrib, e2]
  have h7 : 169 * q = 25 * b + 42 := by omega
  constructor
  · rw [Nat.ModEq]; omega
  · rw [Nat.ModEq]; omega
