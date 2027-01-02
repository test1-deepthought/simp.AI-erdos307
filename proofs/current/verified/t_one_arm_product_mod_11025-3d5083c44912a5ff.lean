
theorem t_one_arm_product_mod_11025 (m : ℕ) (hm : m % 11025 = 3570) :
    (m * (m + 4)) % 11025 = 3255 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 11025 * k + 3570 := ⟨m / 11025, by omega⟩
  have hprod : (11025 * k + 3570) * (11025 * k + 3570 + 4)
      = 11025 * (11025 * k ^ 2 + 7144 * k) + 3570 * 3574 := by ring
  have hnum : (3570 * 3574) % 11025 = 3255 := by norm_num
  rw [hprod, add_comm, Nat.add_mul_mod_self_left]
