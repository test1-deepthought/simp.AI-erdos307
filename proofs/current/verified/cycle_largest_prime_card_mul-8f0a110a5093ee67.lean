import Mathlib

theorem cycle_side_primeFactors_nonempty (M : ℕ) (hM : 2 ≤ M) : M.primeFactors.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  rcases Nat.primeFactors_eq_empty.mp h with h0 | h1
  · omega
  · omega

theorem cycle_largest_prime_card_mul (M N : ℕ) (hN : 2 ≤ N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    N.primeFactors.card * N ≤ N.primeFactors.max' (cycle_side_primeFactors_nonempty N hN) * M := by
  set R := N.primeFactors.max' (cycle_side_primeFactors_nonempty N hN) with hRdef
  have hRmem : R ∈ N.primeFactors := Finset.max'_mem _ _
  have hRmax : ∀ q ∈ N.primeFactors, q ≤ R := fun q hq => Finset.le_max' _ _ hq
  have hRprime : Nat.Prime R := Nat.prime_of_mem_primeFactors hRmem
  have hdvd : R ∣ N := Nat.dvd_of_mem_primeFactors hRmem
  have hsq : N.primeFactors.card * (N / R) ≤ M := by
    rw [← hNM]
    have h1 : (∑ q ∈ N.primeFactors, (N / R)) = N.primeFactors.card * (N / R) := by
      rw [Finset.sum_const, smul_eq_mul]
    rw [← h1]
    refine Finset.sum_le_sum (fun q hq => ?_)
    exact Nat.div_le_div_left (hRmax q hq) (Nat.prime_of_mem_primeFactors hq).pos
  have hcomm : (N / R) * R = N := by
    rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hdvd
  calc N.primeFactors.card * N = N.primeFactors.card * ((N / R) * R) := by rw [hcomm]
    _ = N.primeFactors.card * (N / R) * R := by rw [Nat.mul_assoc]
    _ ≤ M * R := Nat.mul_le_mul_right R hsq
    _ = R * M := Nat.mul_comm M R
