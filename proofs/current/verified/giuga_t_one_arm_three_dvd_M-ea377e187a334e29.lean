-- simp.AI include begin: t_one_arm_three_dvd_cofactor sha256=09e456efd1bfb54b4ee3be1fb9d66ca30c9f597639c7a850c0b3a65c5b93c6b9
theorem t_one_arm_three_dvd_cofactor (m P : ℕ) (hm : 2 ≤ m) (hP : Nat.Prime P)
    (hPm : P = m + 4) (hM2 : Nat.Prime (m * (m + 4) - 2)) : 3 ∣ m := by
  by_contra h
  have hm0 : m % 3 ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
  have hcases : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
    have hdiv : 3 ∣ m * (m + 4) - 2 := by
      refine ⟨3 * k * k + 6 * k + 1, ?_⟩
      have hexp : (3 * k + 1) * (3 * k + 1 + 4) = 3 * (3 * k * k + 6 * k + 1) + 2 := by ring
      rw [hk, hexp]
      omega
    rcases hM2.eq_one_or_self_of_dvd 3 hdiv with h3 | h3
    · omega
    · have h5 : m * (m + 4) = 5 := by omega
      nlinarith
  · obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
    have hdiv : 3 ∣ P := by
      refine ⟨k + 2, ?_⟩
      rw [hPm, hk]
      ring
    rcases hP.eq_one_or_self_of_dvd 3 hdiv with h3 | h3
    · omega
    · omega
-- simp.AI include end: t_one_arm_three_dvd_cofactor

theorem giuga_t_one_arm_three_dvd_M (M P : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hP : P ∈ M.primeFactors)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hsum : (∑ q ∈ (M / P).primeFactors, (M / P) / q) = 2 * (M / P) - 1)
    (hPeq : M / P + 4 = P)
    (hM2 : Nat.Prime (M - 2)) :
    (3 : ℕ) ∈ M.primeFactors := by
  have hPprime : Nat.Prime P := (Nat.mem_primeFactors.mp hP).1
  have hPdvd : P ∣ M := (Nat.mem_primeFactors.mp hP).2.1
  have hPm : P * (M / P) = M := Nat.mul_div_cancel' hPdvd
  have hmul : (M / P) * (M / P + 4) = M := by
    calc (M / P) * (M / P + 4) = (M / P) * P := by rw [hPeq]
      _ = P * (M / P) := Nat.mul_comm _ _
      _ = M := hPm
  have hmne : M / P ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hPm
    omega
  have hm1 : M / P ≠ 1 := by
    intro h1
    rw [h1] at hsum
    simp only [Nat.primeFactors_one, Finset.sum_empty, Nat.mul_one] at hsum
    omega
  have hm2 : 2 ≤ M / P := by omega
  have hM2' : Nat.Prime ((M / P) * (M / P + 4) - 2) := by
    rw [hmul]; exact hM2
  have h3m : 3 ∣ M / P := t_one_arm_three_dvd_cofactor (M / P) P hm2 hPprime hPeq.symm hM2'
  have h3M : 3 ∣ M := by
    rcases h3m with ⟨c, hc⟩
    refine ⟨P * c, ?_⟩
    rw [← hPm, hc]
    ring
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3M, by omega⟩
