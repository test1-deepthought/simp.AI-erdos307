
lemma neg_one_pow_choose_eq_mod_four (c : ℕ)
    (h : (-1 : ℤ) ^ c = (-1 : ℤ) ^ Nat.choose c 2) :
    c % 4 = 0 ∨ c % 4 = 3 := by
  have hne : (-1 : ℤ) ≠ 1 := by norm_num
  have h1 : ((-1 : ℤ) ^ c = 1) ↔ ((-1 : ℤ) ^ Nat.choose c 2 = 1) := by
    rw [h]
  rw [neg_one_pow_eq_one_iff_even hne, neg_one_pow_eq_one_iff_even hne] at h1
  have hpar : c % 2 = (Nat.choose c 2) % 2 := by
    have h0 : (c % 2 = 0) ↔ (Nat.choose c 2 % 2 = 0) := by
      simpa [Nat.even_iff] using h1
    have hc2lt : c % 2 < 2 := Nat.mod_lt c (by norm_num)
    have hk2lt : (Nat.choose c 2) % 2 < 2 := Nat.mod_lt (Nat.choose c 2) (by norm_num)
    interval_cases hc : c % 2 <;> interval_cases hk : (Nat.choose c 2) % 2 <;> simp_all
  have hdecomp : c = 4 * (c / 4) + c % 4 := by
    have := Nat.mod_add_div c 4
    omega
  have hlt4 : c % 4 < 4 := Nat.mod_lt c (by norm_num)
  interval_cases hr : c % 4
  · exact Or.inl rfl
  · have hc : c = 4 * (c / 4) + 1 := by omega
    have hchoose_mod : Nat.choose c 2 % 2 = 0 := by
      let q := c / 4
      have hc' : c = 4 * q + 1 := by simpa [q] using hc
      rw [hc', Nat.choose_two_right]
      have hsub : 4 * q + 1 - 1 = 4 * q := by omega
      rw [hsub]
      have hdiv : 2 ∣ 4 * q := ⟨2 * q, by ring⟩
      rw [Nat.mul_div_assoc (4 * q + 1) hdiv]
      have hhalf : (4 * q) / 2 = 2 * q := by omega
      rw [hhalf]
      have hzero : (2 * q) % 2 = 0 := by omega
      rw [Nat.mul_mod, hzero] <;> norm_num
    have hc_mod2 : c % 2 = 1 := by omega
    omega
  · have hc : c = 4 * (c / 4) + 2 := by omega
    have hchoose_mod : Nat.choose c 2 % 2 = 1 := by
      let q := c / 4
      have hc' : c = 4 * q + 2 := by simpa [q] using hc
      rw [hc', Nat.choose_two_right]
      have hsub : 4 * q + 2 - 1 = 4 * q + 1 := by omega
      rw [hsub]
      have hcomm : (4 * q + 2) * (4 * q + 1) = (4 * q + 1) * (4 * q + 2) := by ring
      rw [hcomm]
      have hdiv : 2 ∣ 4 * q + 2 := ⟨2 * q + 1, by ring⟩
      rw [Nat.mul_div_assoc (4 * q + 1) hdiv]
      have hhalf : (4 * q + 2) / 2 = 2 * q + 1 := by omega
      rw [hhalf]
      have h1mod : (4 * q + 1) % 2 = 1 := by omega
      have h2mod : (2 * q + 1) % 2 = 1 := by omega
      rw [Nat.mul_mod, h1mod, h2mod] <;> norm_num
    have hc_mod2 : c % 2 = 0 := by omega
    omega
  · exact Or.inr rfl
