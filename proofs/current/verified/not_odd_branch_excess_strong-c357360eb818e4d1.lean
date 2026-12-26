import Mathlib

/-! ## Refutation of `odd_branch_excess_strong`

The statement omitted the hypothesis that `q2` is an odd prime. The witness
`(m, q1, q2) = (3, 5, 1)` satisfies every hypothesis: `3 + 1 = 2 * 3` and
`5 * 1 = 3 + 2 * (3/3) = 5`, yet `5 * 3 = 15 > 2 * 1 + 9 = 11`. -/

theorem not_odd_branch_excess_strong : ¬ (∀ (m q1 q2 : ℕ), 2 ≤ m → Nat.Prime q1 → Odd q1 → q1 ≠ q2 → q1 + q2 = 2 * m → q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r) → 5 * m ≤ 2 * (∑ r ∈ m.primeFactors, m / r) + 9) := by
  intro h
  have hpf : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors (by norm_num)
  have h1 := h 3 5 1 (by norm_num) (by norm_num) ⟨2, by norm_num⟩ (by norm_num) (by norm_num)
    (by simp [hpf])
  norm_num at h1
