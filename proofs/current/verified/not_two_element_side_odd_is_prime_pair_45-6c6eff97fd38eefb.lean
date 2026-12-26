
theorem not_two_element_side_odd_is_prime_pair_45 :
    ¬ (∀ N : ℕ, N.primeFactors.card = 2 → Odd N →
      ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 ≠ q2 ∧
        N = q1 * q2 ∧ Odd q1 ∧ Odd q2) := by
  intro h
  have h45 : (45 : ℕ).primeFactors = ({3, 5} : Finset ℕ) := by
    have e : (45 : ℕ) = 3 ^ 2 * 5 ^ 1 := by norm_num
    rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) (by norm_num : Nat.Prime 3),
      Nat.primeFactors_prime_pow (by norm_num) (by norm_num : Nat.Prime 5)]
    ext x
    simp
  have hcard : (45 : ℕ).primeFactors.card = 2 := by
    rw [h45]
    decide
  obtain ⟨q1, q2, hp1, hp2, hne, heq, ho1, ho2⟩ := h 45 hcard ⟨22, rfl⟩
  have hdvd : q1 ∣ 45 := ⟨q2, by omega⟩
  have key : q1 = 3 ∨ q1 = 5 := by
    have h1 : q1 ∣ 3 * 15 := by simpa using hdvd
    rcases hp1.dvd_mul.mp h1 with h2 | h2
    · left
      have hle : q1 ≤ 3 := Nat.le_of_dvd (by norm_num) h2
      have h2ne : q1 ≠ 2 := by rintro rfl; norm_num at h2
      have := hp1.two_le
      omega
    · have h3 : q1 ∣ 3 * 5 := by simpa using h2
      rcases hp1.dvd_mul.mp h3 with h4 | h4
      · left
        have hle : q1 ≤ 3 := Nat.le_of_dvd (by norm_num) h4
        have h2ne : q1 ≠ 2 := by rintro rfl; norm_num at h4
        have := hp1.two_le
        omega
      · right
        have hle : q1 ≤ 5 := Nat.le_of_dvd (by norm_num) h4
        have h2ne : q1 ≠ 2 := by rintro rfl; norm_num at h4
        have h3ne : q1 ≠ 3 := by rintro rfl; norm_num at h4
        have h4ne : q1 ≠ 4 := by rintro rfl; norm_num at hp1
        have := hp1.two_le
        omega
  rcases key with h3 | h5
  · rw [h3] at heq
    have hmul : 3 * q2 = 3 * 15 := by rw [← heq]
    have hq2 : q2 = 15 := Nat.mul_left_cancel (by norm_num) hmul
    rw [hq2] at hp2
    norm_num at hp2
  · rw [h5] at heq
    have hmul : 5 * q2 = 5 * 9 := by rw [← heq]
    have hq2 : q2 = 9 := Nat.mul_left_cancel (by norm_num) hmul
    rw [hq2] at hp2
    norm_num at hp2
