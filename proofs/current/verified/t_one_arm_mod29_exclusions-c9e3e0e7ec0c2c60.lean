theorem t_one_arm_mod29_exclusions (m : ℕ) (hm : 2 ≤ m)
    (hderiv : (∑ q ∈ m.primeFactors, m / q) = 2 * m - 1)
    (hP : Nat.Prime (m + 4)) (hM2 : Nat.Prime (m * (m + 4) - 2)) :
    m % 29 ≠ 6 ∧ m % 29 ≠ 19 ∧ m % 29 ≠ 25 := by
  have hpf5 : (5 : ℕ).primeFactors = {5} := Nat.Prime.primeFactors (by norm_num)
  have hq : ¬ (29 ∣ m * (m + 4) - 2) := by
    intro hd
    have hEq : m * (m + 4) - 2 = 29 :=
      (Nat.Prime.dvd_iff_eq hM2 (by norm_num : (29 : ℕ) ≠ 1)).mp hd
    have hmul : m * (m + 4) = 31 := by omega
    have hle5 : m ≤ 5 := by
      by_contra hcon
      push_neg at hcon
      nlinarith [hm, hmul]
    interval_cases m <;> norm_num at hmul
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hq
    obtain ⟨k, hk⟩ : ∃ k, m = 29 * k + 6 := ⟨m / 29, by omega⟩
    have hmul : m * (m + 4) = 2 + 29 * (29 * k ^ 2 + 16 * k + 2) := by
      rw [hk]
      ring
    rw [hmul, Nat.add_sub_cancel_left]
    exact dvd_mul_right 29 _
  · intro h
    apply hq
    obtain ⟨k, hk⟩ : ∃ k, m = 29 * k + 19 := ⟨m / 29, by omega⟩
    have hmul : m * (m + 4) = 2 + 29 * (29 * k ^ 2 + 42 * k + 15) := by
      rw [hk]
      ring
    rw [hmul, Nat.add_sub_cancel_left]
    exact dvd_mul_right 29 _
  · intro h
    have hm4 : m + 4 = 29 * ((m + 4) / 29) := by omega
    have hdvd : 29 ∣ m + 4 := ⟨(m + 4) / 29, hm4⟩
    have hEq : m + 4 = 29 := (Nat.Prime.dvd_iff_eq hP (by norm_num : (29 : ℕ) ≠ 1)).mp hdvd
    have hm25 : m = 25 := by omega
    subst hm25
    have hpf25 : (25 : ℕ).primeFactors = {5} := by
      have h25 : (25 : ℕ) = 5 * 5 := by norm_num
      rw [h25, Nat.primeFactors_mul (by norm_num : (5 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0),
        hpf5]
      decide
    have hval : (∑ q ∈ (25 : ℕ).primeFactors, 25 / q) = 5 := by
      rw [hpf25]
      decide
    rw [hval] at hderiv
    omega