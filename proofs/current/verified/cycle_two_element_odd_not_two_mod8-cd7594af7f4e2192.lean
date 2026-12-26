import Mathlib

theorem cycle_two_element_odd_not_two_mod8 (M N q1 q2 : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcard : N.primeFactors.card = 2)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2)
    (hNq : N = q1 * q2) (hMq : M = q1 + q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2) :
    M % 4 = 2 ∧ q1 % 4 = q2 % 4 ∧ M % 8 ≠ 1 := by
  have hq1odd : q1 % 2 = 1 := Nat.odd_iff.mp hodd1
  have hq2odd : q2 % 2 = 1 := Nat.odd_iff.mp hodd2
  have h2 : 2 ∣ M := by
    rw [hMq]; omega
  have h4 : ¬ (4 ∣ M) := by
    intro h
    have h2 := hsqM 2 (by simpa using h)
    simp at h2
  have hM4 : M % 4 = 2 := by omega
  have hq4 : q1 % 4 = q2 % 4 := by
    rw [hMq] at hM4; omega
  have hM8 : M % 8 ≠ 1 := by omega
  exact ⟨hM4, hq4, hM8⟩
