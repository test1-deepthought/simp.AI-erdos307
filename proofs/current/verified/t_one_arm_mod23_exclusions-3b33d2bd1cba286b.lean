theorem t_one_arm_mod23_exclusions (m : ℕ) (hm : 2 ≤ m)
    (hderiv : (∑ q ∈ m.primeFactors, m / q) = 2 * m - 1)
    (hP : Nat.Prime (m + 4)) (hM2 : Nat.Prime (m * (m + 4) - 2)) :
    m % 23 ≠ 9 ∧ m % 23 ≠ 10 ∧ m % 23 ≠ 19 := by
  have hpf19 : (19 : ℕ).primeFactors = {19} := Nat.Prime.primeFactors (by norm_num)
  have hq : ¬ (23 ∣ m * (m + 4) - 2) := by
    intro hd
    have hEq : m * (m + 4) - 2 = 23 :=
      (Nat.Prime.dvd_iff_eq hM2 (by norm_num : (23 : ℕ) ≠ 1)).mp hd
    have hmul : m * (m + 4) = 25 := by omega
    have hle5 : m ≤ 5 := by
      by_contra hcon
      push_neg at hcon
      nlinarith [hm, hmul]
    interval_cases m <;> norm_num at hmul
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hq
    obtain ⟨k, hk⟩ : ∃ k, m = 23 * k + 9 := ⟨m / 23, by omega⟩
    have hmul : m * (m + 4) = 2 + 23 * (23 * k ^ 2 + 22 * k + 5) := by
      rw [hk]
      ring
    rw [hmul, Nat.add_sub_cancel_left]
    exact dvd_mul_right 23 _
  · intro h
    apply hq
    obtain ⟨k, hk⟩ : ∃ k, m = 23 * k + 10 := ⟨m / 23, by omega⟩
    have hmul : m * (m + 4) = 2 + 23 * (23 * k ^ 2 + 24 * k + 6) := by
      rw [hk]
      ring
    rw [hmul, Nat.add_sub_cancel_left]
    exact dvd_mul_right 23 _
  · intro h
    have hm4 : m + 4 = 23 * ((m + 4) / 23) := by omega
    have hdvd : 23 ∣ m + 4 := ⟨(m + 4) / 23, hm4⟩
    have hEq : m + 4 = 23 := (Nat.Prime.dvd_iff_eq hP (by norm_num : (23 : ℕ) ≠ 1)).mp hdvd
    have hm19 : m = 19 := by omega
    subst hm19
    have hval : (∑ q ∈ (19 : ℕ).primeFactors, 19 / q) = 1 := by
      rw [hpf19]
      decide
    rw [hval] at hderiv
    omega