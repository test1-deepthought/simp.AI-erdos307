import Mathlib

theorem not_odd_two_element_side_parity_cycle :
    ¬ (∀ M N q1 q2 : ℕ, 2 ≤ M → M = q1 + q2 → Squarefree M → Nat.Prime q1 →
      Nat.Prime q2 → Odd q1 → Odd q2 → M.primeFactors.card = 2 → False) := by
  intro h
  have h3 : Nat.Prime 3 := by decide
  have h19 : Nat.Prime 19 := by decide
  have hsq : Squarefree (22 : ℕ) := by
    intro x hx
    have hle : x * x ≤ 22 := Nat.le_of_dvd (by norm_num) hx
    have hx5 : x ≤ 5 := by
      by_contra hc
      have h6 : 6 ≤ x := by omega
      have h36 : 36 ≤ x * x := by nlinarith
      omega
    interval_cases x
    · simp at hx
    · exact isUnit_one
    · norm_num at hx
    · norm_num at hx
    · norm_num at hx
    · norm_num at hx
  have hcard : (22 : ℕ).primeFactors.card = 2 := by
    have h1 : (22 : ℕ).primeFactors = {2, 11} := by
      have hmul : (22 : ℕ) = 2 * 11 := by norm_num
      rw [hmul]
      rw [Nat.primeFactors_mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (11 : ℕ) ≠ 0)]
      rw [Nat.Prime.primeFactors (by decide : Nat.Prime 2),
        Nat.Prime.primeFactors (by decide : Nat.Prime 11)]
      simp
    rw [h1]
    simp
  exact h 22 57 3 19 (by norm_num) (by norm_num) hsq h3 h19 (by decide) (by decide) hcard
