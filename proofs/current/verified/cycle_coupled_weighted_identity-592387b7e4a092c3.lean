theorem cycle_coupled_weighted_identity (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    ((∑ p ∈ M.primeFactors, (N - M / p) * (M / p)) = N ^ 2 - ∑ p ∈ M.primeFactors, (M / p) ^ 2) ∧
    ((∑ q ∈ N.primeFactors, (M - N / q) * (N / q)) = M ^ 2 - ∑ q ∈ N.primeFactors, (N / q) ^ 2) := by
  constructor
  · have hle : ∀ p ∈ M.primeFactors, M / p ≤ N := by
      intro p hp
      calc M / p ≤ ∑ r ∈ M.primeFactors, M / r :=
            Finset.single_le_sum (fun r _ => Nat.zero_le _) hp
        _ = N := hMN
    have hpoint : ∀ p ∈ M.primeFactors,
        (N - M / p) * (M / p) + (M / p) ^ 2 = N * (M / p) := by
      intro p hp
      have hx : M / p ≤ N := hle p hp
      have h1 : (N - M / p) * (M / p) = N * (M / p) - (M / p) * (M / p) := Nat.sub_mul N (M / p) (M / p)
      have h2 : (M / p) * (M / p) ≤ N * (M / p) := Nat.mul_le_mul_right (M / p) hx
      rw [h1, ← pow_two (M / p)]
      exact Nat.sub_add_cancel (by simpa [pow_two] using h2)
    have hsum := Finset.sum_congr rfl hpoint
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hMN] at hsum
    have key : N ^ 2 = (∑ p ∈ M.primeFactors, (N - M / p) * (M / p)) + ∑ p ∈ M.primeFactors, (M / p) ^ 2 := by
      rw [pow_two, ← hsum]
    omega
  · have hle : ∀ q ∈ N.primeFactors, N / q ≤ M := by
      intro q hq
      calc N / q ≤ ∑ r ∈ N.primeFactors, N / r :=
            Finset.single_le_sum (fun r _ => Nat.zero_le _) hq
        _ = M := hNM
    have hpoint : ∀ q ∈ N.primeFactors,
        (M - N / q) * (N / q) + (N / q) ^ 2 = M * (N / q) := by
      intro q hq
      have hx : N / q ≤ M := hle q hq
      have h1 : (M - N / q) * (N / q) = M * (N / q) - (N / q) * (N / q) := Nat.sub_mul M (N / q) (N / q)
      have h2 : (N / q) * (N / q) ≤ M * (N / q) := Nat.mul_le_mul_right (N / q) hx
      rw [h1, ← pow_two (N / q)]
      exact Nat.sub_add_cancel (by simpa [pow_two] using h2)
    have hsum := Finset.sum_congr rfl hpoint
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hNM] at hsum
    have key : M ^ 2 = (∑ q ∈ N.primeFactors, (M - N / q) * (N / q)) + ∑ q ∈ N.primeFactors, (N / q) ^ 2 := by
      rw [pow_two, ← hsum]
    omega
