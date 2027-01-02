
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
