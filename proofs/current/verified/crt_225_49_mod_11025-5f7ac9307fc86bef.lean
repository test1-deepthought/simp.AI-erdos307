
theorem crt_225_49_mod_11025 (m : ℕ) (h225 : m % 225 = 195) (h49 : m % 49 = 42) :
    m % 11025 = 3570 := by
  obtain ⟨a, ha⟩ : ∃ a, m = 225 * a + 195 := ⟨m / 225, by omega⟩
  have h1 : (225 * a + 195) % 49 = 42 := by rw [← ha]; exact h49
  have h2 : a % 49 = 15 := by omega
  obtain ⟨k, hk⟩ : ∃ k, a = 49 * k + 15 := ⟨a / 49, by omega⟩
  have hm : m = 11025 * k + 3570 := by rw [ha, hk]; ring
  rw [hm, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by norm_num : 3570 < 11025)]
