theorem odd_branch_split_parameterized_prime_search_impossible :
    ∀ m : ℕ, 2 ≤ m → Squarefree m → Odd m →
      ¬ (∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ Odd q1 ∧ Odd q2 ∧ q1 ≠ q2 ∧
        q1 + q2 = 2 * m ∧ q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s) ∧
        (∑ s ∈ m.primeFactors, m / s) ≤ m) := by
  intro m hm hsq hodd h
  obtain ⟨q1, q2, hq1, hq2, ho1, ho2, hne, hsum, hprod, hD⟩ := h
  have hq1ge3 : 3 ≤ q1 := by
    obtain ⟨k, hk⟩ := ho1
    have hq1two : 2 ≤ q1 := hq1.two_le
    omega
  have hq2ge3 : 3 ≤ q2 := by
    obtain ⟨k, hk⟩ := ho2
    have hq2two : 2 ≤ q2 := hq2.two_le
    omega
  have hlowZ : (6 * (m : ℤ) - 9) ≤ (q1 : ℤ) * (q2 : ℤ) := by
    have hq1Z : (3 : ℤ) ≤ q1 := by exact_mod_cast hq1ge3
    have hq2Z : (3 : ℤ) ≤ q2 := by exact_mod_cast hq2ge3
    have hsumZ : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hsum
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (q1 : ℤ) - 3 by omega)
      (show (0 : ℤ) ≤ (q2 : ℤ) - 3 by omega)]
  have hupper : q1 * q2 ≤ 3 * m := by
    omega
  have hupperZ : (q1 : ℤ) * (q2 : ℤ) ≤ 3 * (m : ℤ) := by exact_mod_cast hupper
  have hmle3Z : (m : ℤ) ≤ 3 := by nlinarith [hlowZ, hupperZ]
  have hmle3 : m ≤ 3 := by exact_mod_cast hmle3Z
  have hmge3 : 3 ≤ m := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hm3 : m = 3 := by omega
  subst hm3
  have hD3 : (∑ s ∈ (3 : ℕ).primeFactors, 3 / s) = 1 := by norm_num
  rw [hD3] at hprod
  omega
