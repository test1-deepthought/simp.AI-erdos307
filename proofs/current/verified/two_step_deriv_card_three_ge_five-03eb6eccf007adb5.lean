open Nat

theorem two_step_deriv_card_three_ge_five (N : ℕ) (hcard : N.primeFactors.card = 3)
    (hmin : ∀ q ∈ N.primeFactors, 5 ≤ q) :
    2 * (∑ q ∈ N.primeFactors, N / q) < N := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hP⟩ := Finset.card_eq_three.mp hcard
  have hNpos : 0 < N := by
    by_contra h
    have hN0 : N = 0 := by omega
    rw [hN0] at hcard
    simp at hcard
  have ha : a ∈ N.primeFactors := by rw [hP]; simp
  have hb : b ∈ N.primeFactors := by rw [hP]; simp
  have hc : c ∈ N.primeFactors := by rw [hP]; simp
  have ha5 : 5 ≤ a := hmin a ha
  have hb5 : 5 ≤ b := hmin b hb
  have hc5 : 5 ≤ c := hmin c hc
  have hpa : Nat.Prime a := (Nat.mem_primeFactors.mp ha).1
  have hpb : Nat.Prime b := (Nat.mem_primeFactors.mp hb).1
  have hpc : Nat.Prime c := (Nat.mem_primeFactors.mp hc).1
  have had : a ∣ N := (Nat.mem_primeFactors.mp ha).2.1
  have hbd : b ∣ N := (Nat.mem_primeFactors.mp hb).2.1
  have hcd : c ∣ N := (Nat.mem_primeFactors.mp hc).2.1
  have div5 : ∀ x : ℕ, 5 ≤ x → x ∣ N → 5 * (N / x) ≤ N := by
    intro x hx hd
    have h := Nat.div_mul_cancel hd
    calc 5 * (N / x) ≤ x * (N / x) := Nat.mul_le_mul_right _ hx
      _ = (N / x) * x := Nat.mul_comm _ _
      _ = N := h
  have div7 : ∀ x : ℕ, 7 ≤ x → x ∣ N → 7 * (N / x) ≤ N := by
    intro x hx hd
    have h := Nat.div_mul_cancel hd
    calc 7 * (N / x) ≤ x * (N / x) := Nat.mul_le_mul_right _ hx
      _ = (N / x) * x := Nat.mul_comm _ _
      _ = N := h
  have low : ∀ x : ℕ, 5 ≤ x → Nat.Prime x → x < 7 → x = 5 := by
    intro x hx5 hxp hx7
    interval_cases x
    · omega
    · norm_num [Nat.Prime] at hxp
  have get7 : ∀ x y : ℕ, 5 ≤ x → 5 ≤ y → Nat.Prime x → Nat.Prime y →
      x ≠ y → x < 7 → y < 7 → False := by
    intro x y hx5 hy5 hxp hyp hne hx7 hy7
    have hx := low x hx5 hxp hx7
    have hy := low y hy5 hyp hy7
    exact hne (by omega)
  have hA : 5 * (N / a) ≤ N := div5 a ha5 had
  have hB : 5 * (N / b) ≤ N := div5 b hb5 hbd
  have hC : 5 * (N / c) ≤ N := div5 c hc5 hcd
  have two7 : (7 ≤ a ∧ 7 ≤ b) ∨ (7 ≤ a ∧ 7 ≤ c) ∨ (7 ≤ b ∧ 7 ≤ c) := by
    by_cases h1 : 7 ≤ a
    · by_cases h2 : 7 ≤ b
      · exact Or.inl ⟨h1, h2⟩
      · by_cases h3 : 7 ≤ c
        · exact Or.inr (Or.inl ⟨h1, h3⟩)
        · exfalso
          exact get7 b c hb5 hc5 hpb hpc hbc (by omega) (by omega)
    · by_cases h2 : 7 ≤ b
      · by_cases h3 : 7 ≤ c
        · exact Or.inr (Or.inr ⟨h2, h3⟩)
        · exfalso
          exact get7 a c ha5 hc5 hpa hpc hac (by omega) (by omega)
      · exfalso
        exact get7 a b ha5 hb5 hpa hpb hab (by omega) (by omega)
  have hsum : (∑ q ∈ N.primeFactors, N / q) = N / a + N / b + N / c := by
    rw [hP]
    simp [Finset.sum_insert, hab, hac, hbc]
    omega
  have key : 2 * (N / a + N / b + N / c) < N := by
    rcases two7 with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · have e1 := div7 a h1 had
      have e2 := div7 b h2 hbd
      have hq : ((2 * (N / a + N / b + N / c) : ℕ) : ℚ) < (N : ℚ) := by
        have q1 : (7 : ℚ) * ((N / a : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast e1
        have q2 : (7 : ℚ) * ((N / b : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast e2
        have q3 : (5 : ℚ) * ((N / c : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast hC
        have qN : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hNpos
        push_cast
        linarith
      exact_mod_cast hq
    · have e1 := div7 a h1 had
      have e3 := div7 c h3 hcd
      have hq : ((2 * (N / a + N / b + N / c) : ℕ) : ℚ) < (N : ℚ) := by
        have q1 : (7 : ℚ) * ((N / a : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast e1
        have q3 : (7 : ℚ) * ((N / c : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast e3
        have q2 : (5 : ℚ) * ((N / b : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast hB
        have qN : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hNpos
        push_cast
        linarith
      exact_mod_cast hq
    · have e2 := div7 b h2 hbd
      have e3 := div7 c h3 hcd
      have hq : ((2 * (N / a + N / b + N / c) : ℕ) : ℚ) < (N : ℚ) := by
        have q2 : (7 : ℚ) * ((N / b : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast e2
        have q3 : (7 : ℚ) * ((N / c : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast e3
        have q1 : (5 : ℚ) * ((N / a : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast hA
        have qN : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hNpos
        push_cast
        linarith
      exact_mod_cast hq
  rw [hsum]
  exact key
