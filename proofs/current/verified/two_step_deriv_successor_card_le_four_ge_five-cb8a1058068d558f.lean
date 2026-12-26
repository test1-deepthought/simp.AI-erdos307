open Nat

theorem two_step_deriv_successor_card_le_four_ge_five (N : ℕ)
    (hcard : N.primeFactors.card ≤ 4)
    (hmin : ∀ q ∈ N.primeFactors, 5 ≤ q) :
    5 * (∑ q ∈ N.primeFactors, N / q) ≤ 4 * N := by
  classical
  have hterm : ∀ q ∈ N.primeFactors, N / q ≤ N / 5 := by
    intro q hq
    exact Nat.div_le_div_left (hmin q hq) (by norm_num)
  have h1 : (∑ q ∈ N.primeFactors, N / q) ≤ N.primeFactors.card * (N / 5) := by
    calc (∑ q ∈ N.primeFactors, N / q)
        ≤ ∑ _q ∈ N.primeFactors, N / 5 := Finset.sum_le_sum hterm
      _ = N.primeFactors.card * (N / 5) := by
          rw [Finset.sum_const]
          simp [nsmul_eq_mul]
  have h3 : 5 * (N / 5) ≤ N := by
    calc 5 * (N / 5) = (N / 5) * 5 := Nat.mul_comm _ _
      _ ≤ N := Nat.div_mul_le_self N 5
  calc 5 * (∑ q ∈ N.primeFactors, N / q)
      ≤ 5 * (N.primeFactors.card * (N / 5)) := Nat.mul_le_mul_left 5 h1
    _ = N.primeFactors.card * (5 * (N / 5)) := by ring
    _ ≤ 4 * (5 * (N / 5)) := Nat.mul_le_mul_right _ hcard
    _ ≤ 4 * N := Nat.mul_le_mul_left 4 h3
