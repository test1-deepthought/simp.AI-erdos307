import Mathlib

theorem not_odd_branch_least_prime_mul_dvd : ¬ (∀ (m q2 D r : ℕ), Squarefree m → r ∈ m.primeFactors → r ∣ q2 ^ 2 + 2 * (m / r) → r ∣ q2 ^ 2 + 2 * D) := by
  intro H
  have hsq : Squarefree 30 := by
    intro x hx
    have hxle : x * x ≤ 30 := Nat.le_of_dvd (by norm_num) hx
    have hx5 : x ≤ 5 := by nlinarith
    interval_cases x <;> simp_all
  have hr : 3 ∈ (30 : ℕ).primeFactors := by
    rw [Nat.mem_primeFactors]
    norm_num
  have hdiv : 3 ∣ (1 : ℕ) ^ 2 + 2 * (30 / 3) := by norm_num
  have hbad : 3 ∣ (1 : ℕ) ^ 2 + 2 * 0 := H 30 1 0 3 hsq hr hdiv
  norm_num at hbad
