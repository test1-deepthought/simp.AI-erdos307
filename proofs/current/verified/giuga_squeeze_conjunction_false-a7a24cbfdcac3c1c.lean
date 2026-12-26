-- Giuga squeeze conjunction is false: third conjunct contradicts not_pow18_le_four_r_add_one

-- simp.AI include begin: not_pow18_le_four_r_add_one sha256=a7f8f92672f6f9a63e3e0c2c5f8267cb6c5a65ca3a081b8762955ee391b67a2a
theorem not_pow18_le_four_r_add_one (r : ℕ) (hr : 3 ≤ r) : ¬ (r ^ 18 ≤ 4 * r + 1) := by
  intro h
  have h3 : 4 * r + 1 < r ^ 3 := by nlinarith [sq_nonneg (r : ℤ), hr]
  have h15 : 1 ≤ r ^ 15 := Nat.one_le_pow 15 r (by omega)
  have hpow : r ^ 18 = r ^ 3 * r ^ 15 := by
    rw [show (18 : ℕ) = 3 + 15 by norm_num, pow_add]
  nlinarith [hpow, h3, h15]
-- simp.AI include end: not_pow18_le_four_r_add_one

theorem giuga_squeeze_conjunction_false (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : ¬ (r ^ 19 ≤ M / r ∧ r ∣ M / r + 4 ∧ r ^ 18 ≤ 4 * r + 1) := by
  rintro ⟨-, -, h3⟩
  have hpr : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hr2 : 2 ≤ r := hpr.two_le
  have hdvd : r ∣ M := (Nat.mem_primeFactors.mp hr).2.1
  have hne2 : r ≠ 2 := by
    intro h
    subst h
    obtain ⟨j, hj⟩ := hdvd
    obtain ⟨k, hk⟩ := hodd
    omega
  exact not_pow18_le_four_r_add_one r (by omega) h3
