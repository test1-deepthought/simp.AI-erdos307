import Mathlib

/-! ## Refutation of the odd-branch least-prime bound

The registered statement `odd_branch_least_prime_bound` has too weak hypotheses: it
does not require `m` to be the odd half of a cycle side, nor `q1 + q2 = 2 * m`.
Witness `m = 13` (prime), `q1 = 5`, `q2 = 3`, `p = 13`: `D(13) = 1` and
`5 * 3 = 15 = 13 + 2 * 1`, yet `13 ≤ 3^2 + 2 * (13 / 13) = 11` is false. -/

theorem not_odd_branch_least_prime_bound :
    ¬ (∀ m q1 q2 p : ℕ, Nat.Prime q1 → Nat.Prime q2 → p ∈ m.primeFactors →
      q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r) → p ≠ 2 →
      p ≤ q2 ^ 2 + 2 * (m / p)) := by
  intro h
  have hpf : (13 : ℕ).primeFactors = {13} := by
    rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 13)]
  have hsum : (∑ r ∈ (13 : ℕ).primeFactors, 13 / r) = 1 := by
    simp [hpf]
  have hmem : (13 : ℕ) ∈ (13 : ℕ).primeFactors := by
    simp [hpf]
  have hd := h 13 5 3 13 (by norm_num) (by norm_num) hmem (by rw [hsum]) (by norm_num)
  have h11 : (3 : ℕ) ^ 2 + 2 * (13 / 13) = 11 := by norm_num
  rw [h11] at hd
  norm_num at hd
