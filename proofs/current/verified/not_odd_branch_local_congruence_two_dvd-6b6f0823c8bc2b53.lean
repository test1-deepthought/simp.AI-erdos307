import Mathlib

/-! ## Refutation of the coefficient-2 local congruence

The registered statement `odd_branch_local_congruence_two_dvd` omits the relation
`q1 + q2 = 2 * m` (which in the odd two-element branch comes from the second cycle
equation `D(M) = N`, not from `D(2m) = q1*q2` alone). Without it the statement fails:
take `m = 55 = 5 * 11`, `q1 = 3`, `q2 = 29`, `p = 5`. Then `D(55) = 11 + 5 = 16` and
`3 * 29 = 87 = 55 + 2 * 16`, yet `5` does not divide `29^2 + 2 * 11 = 863`. -/

theorem not_odd_branch_local_congruence_two_dvd :
    ¬ (∀ m q1 q2 p : ℕ, Nat.Prime q1 → Nat.Prime q2 → p ∈ m.primeFactors →
      q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r) → p ≠ 2 →
      p ∣ q2 ^ 2 + 2 * (m / p)) := by
  intro h
  have hpf : (55 : ℕ).primeFactors = {5, 11} := by
    have h55 : (55 : ℕ) = 5 * 11 := by norm_num
    rw [h55, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 5),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 11)]
    decide
  have hsum : (∑ r ∈ (55 : ℕ).primeFactors, 55 / r) = 16 := by
    simp [hpf]
  have hmem : (5 : ℕ) ∈ (55 : ℕ).primeFactors := by
    simp [hpf]
  have hd := h 55 3 29 5 (by norm_num) (by norm_num) hmem (by rw [hsum]) (by norm_num)
  have h863 : (29 : ℕ) ^ 2 + 2 * (55 / 5) = 863 := by norm_num
  rw [h863] at hd
  norm_num at hd
