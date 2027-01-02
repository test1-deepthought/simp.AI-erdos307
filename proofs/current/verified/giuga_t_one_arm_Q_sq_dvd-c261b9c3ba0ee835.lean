-- simp.AI include begin: t_one_arm_prime_sq_dvd sha256=9b4959ac7a6628e5ae5e100285bb3d785d5cdf9852c727ab6172226d51323a9e
theorem t_one_arm_prime_sq_dvd (m q : ℕ) (hsq : Squarefree m) (hq : q ∈ m.primeFactors)
    (hcong : ∀ r ∈ m.primeFactors, r ∣ (m / r + 1)) :
    q * q ∣ m + q := by
  obtain ⟨c, hc⟩ := hcong q hq
  have hqdvd : q ∣ m := (Nat.mem_primeFactors.mp hq).2.1
  have hmulq : q * (m / q) = m := Nat.mul_div_cancel' hqdvd
  refine ⟨c, ?_⟩
  have h1 : m + q = q * (m / q + 1) := by
    rw [Nat.mul_add, hmulq, Nat.mul_one]
  rw [h1, hc]
  ring
-- simp.AI include end: t_one_arm_prime_sq_dvd

theorem giuga_t_one_arm_Q_sq_dvd (M P m q : ℕ) (hP : P ∈ M.primeFactors)
    (hPm : P * m = M) (hsqm : Squarefree m) (hq : q ∈ m.primeFactors)
    (hcong : ∀ r ∈ m.primeFactors, r ∣ (m / r + 1)) :
    q * q ∣ M + P * q := by
  obtain ⟨c, hc⟩ := t_one_arm_prime_sq_dvd m q hsqm hq hcong
  refine ⟨P * c, ?_⟩
  have hM : M + P * q = P * (m + q) := by
    rw [Nat.mul_add, hPm]
  rw [hM, hc]
  ring
