theorem t_one_arm_mod19_exclusions (m : ℕ) (hm : 2 ≤ m)
    (hderiv : (∑ q ∈ m.primeFactors, m / q) = 2 * m - 1)
    (hP : Nat.Prime (m + 4)) (hM2 : Nat.Prime (m * (m + 4) - 2)) :
    m % 19 ≠ 3 ∧ m % 19 ≠ 12 ∧ m % 19 ≠ 15 := by
  have hpf3 : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors (by norm_num)
  have hpf5 : (5 : ℕ).primeFactors = {5} := Nat.Prime.primeFactors (by norm_num)
  have hpf15 : (15 : ℕ).primeFactors = {3, 5} := by
    have h15 : (15 : ℕ) = 3 * 5 := by norm_num
    rw [h15, Nat.primeFactors_mul (by norm_num : (3 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0),
      hpf3, hpf5]
    decide
  have hcontra : m * (m + 4) - 2 = 19 → False := by
    intro hEq
    have hmul : m * (m + 4) = 21 := by omega
    have hm3 : m = 3 := by nlinarith [hm, hmul]
    subst hm3
    have hval : (∑ q ∈ (3 : ℕ).primeFactors, 3 / q) = 1 := by
      rw [hpf3]
      decide
    rw [hval] at hderiv
    omega
  have hq19 : ¬ (19 ∣ m * (m + 4) - 2) := by
    intro hd
    exact hcontra ((Nat.Prime.dvd_iff_eq hM2 (by norm_num : (19 : ℕ) ≠ 1)).mp hd)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hq19
    obtain ⟨k, hk⟩ : ∃ k, m = 19 * k + 3 := ⟨m / 19, by omega⟩
    have hmul : m * (m + 4) = 2 + 19 * (19 * k ^ 2 + 10 * k + 1) := by
      rw [hk]
      ring
    rw [hmul, Nat.add_sub_cancel_left]
    exact dvd_mul_right 19 _
  · intro h
    apply hq19
    obtain ⟨k, hk⟩ : ∃ k, m = 19 * k + 12 := ⟨m / 19, by omega⟩
    have hmul : m * (m + 4) = 2 + 19 * (19 * k ^ 2 + 28 * k + 10) := by
      rw [hk]
      ring
    rw [hmul, Nat.add_sub_cancel_left]
    exact dvd_mul_right 19 _
  · intro h
    have hm4 : m + 4 = 19 * ((m + 4) / 19) := by omega
    have hdvd : 19 ∣ m + 4 := ⟨(m + 4) / 19, hm4⟩
    have hEq : m + 4 = 19 := (Nat.Prime.dvd_iff_eq hP (by norm_num : (19 : ℕ) ≠ 1)).mp hdvd
    have hm15 : m = 15 := by omega
    subst hm15
    have hval : (∑ q ∈ (15 : ℕ).primeFactors, 15 / q) = 8 := by
      rw [hpf15]
      decide
    rw [hval] at hderiv
    omega