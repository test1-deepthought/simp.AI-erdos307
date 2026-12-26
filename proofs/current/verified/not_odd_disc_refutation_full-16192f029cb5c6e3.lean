import Mathlib

theorem not_odd_disc_refutation_full :
    ¬ (∀ M N q1 q2 s : ℕ, Nat.Prime q1 → Nat.Prime q2 → Odd q1 → Odd q2 →
      M = q1 + q2 → N = q1 * q2 → Squarefree M → M ^ 2 = 4 * N + s ^ 2 → s = 0) := by
  intro h
  have h3 : Nat.Prime 3 := by decide
  have h7 : Nat.Prime 7 := by decide
  have hsq : Squarefree (10 : ℕ) := by
    intro x hx
    have hle : x * x ≤ 10 := Nat.le_of_dvd (by norm_num) hx
    have hx3 : x ≤ 3 := by
      by_contra hc
      have h4 : 4 ≤ x := by omega
      have h16 : 16 ≤ x * x := by nlinarith
      omega
    interval_cases x
    · simp at hx
    · exact isUnit_one
    · norm_num at hx
    · norm_num at hx
  have hval : (10 : ℕ) ^ 2 = 4 * 21 + 4 ^ 2 := by norm_num
  have h0 : (4 : ℕ) = 0 :=
    h 10 21 3 7 4 h3 h7 (by decide) (by decide) rfl rfl hsq hval
  exact absurd h0 (by decide)
