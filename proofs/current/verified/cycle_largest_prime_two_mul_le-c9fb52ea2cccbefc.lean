import Mathlib

-- simp.AI include begin: cycle_largest_prime_two_card_le sha256=b0378575272031e78fdae2c50956d4d42f957aa6197f38bd42c058645cc0aeef
-- simp.AI include begin: cycle_largest_prime_card_mul sha256=8f0a110a5093ee67d605baa90a371b9a07d8f6359c1af51de7b6ed6dd2d51823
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
-- simp.AI include end: cycle_largest_prime_card_mul

theorem cycle_largest_prime_two_card_le (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    2 * N.primeFactors.card ≤ M := by
  have hne : N.primeFactors.Nonempty := cycle_side_primeFactors_nonempty N hN
  set R := N.primeFactors.max' hne with hRdef
  have hRmem : R ∈ N.primeFactors := Finset.max'_mem _ _
  have hRprime : Nat.Prime R := Nat.prime_of_mem_primeFactors hRmem
  have hdvd : R ∣ N := Nat.dvd_of_mem_primeFactors hRmem
  have hRpos : 0 < R := hRprime.pos
  have hNpos : 0 < N := by omega
  have hnotprime : ¬ Nat.Prime N := by
    intro hp
    have hset : N.primeFactors = {N} := hp.primeFactors
    have hM1 : M = 1 := by
      rw [← hNM, hset, Finset.sum_singleton, Nat.div_self hNpos]
    omega
  have hle : R ≤ N := Nat.le_of_dvd hNpos hdvd
  have hquit : N / R ≠ 1 := by
    intro h
    have hmul : R * (N / R) = N := Nat.mul_div_cancel' hdvd
    rw [h, mul_one] at hmul
    exact absurd (hmul ▸ hRprime) hnotprime
  have hge2 : 2 ≤ N / R := by
    have h1 : 0 < N / R := Nat.div_pos hle hRpos
    omega
  have hNR : 2 * R ≤ N := by
    calc 2 * R ≤ (N / R) * R := Nat.mul_le_mul_right R hge2
      _ = R * (N / R) := Nat.mul_comm _ _
      _ = N := Nat.mul_div_cancel' hdvd
  have hmulbound : N.primeFactors.card * N ≤ R * M :=
    cycle_largest_prime_card_mul M N hN hNM
  have hchain : (N.primeFactors.card * 2) * R ≤ M * R := by
    calc (N.primeFactors.card * 2) * R
        = N.primeFactors.card * (2 * R) := by ring
      _ ≤ N.primeFactors.card * N := Nat.mul_le_mul_left _ hNR
      _ ≤ R * M := hmulbound
      _ = M * R := Nat.mul_comm R M
  have := Nat.le_of_mul_le_mul_right hchain hRpos
  omega
-- simp.AI include end: cycle_largest_prime_two_card_le

theorem cycle_largest_prime_two_mul_le (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    2 * N.primeFactors.max' (cycle_side_primeFactors_nonempty N hN) ≤ N := by
  have hne : N.primeFactors.Nonempty := cycle_side_primeFactors_nonempty N hN
  set R := N.primeFactors.max' hne with hRdef
  have hRmem : R ∈ N.primeFactors := Finset.max'_mem _ _
  have hRprime : Nat.Prime R := Nat.prime_of_mem_primeFactors hRmem
  have hdvd : R ∣ N := Nat.dvd_of_mem_primeFactors hRmem
  have hRpos : 0 < R := hRprime.pos
  have hNpos : 0 < N := by omega
  have hnotprime : ¬ Nat.Prime N := by
    intro hp
    have hset : N.primeFactors = {N} := hp.primeFactors
    have hM1 : M = 1 := by
      rw [← hNM, hset, Finset.sum_singleton, Nat.div_self hNpos]
    omega
  have hle : R ≤ N := Nat.le_of_dvd hNpos hdvd
  have hne1 : N / R ≠ 1 := by
    intro h
    have hmul : R * (N / R) = N := Nat.mul_div_cancel' hdvd
    rw [h, mul_one] at hmul
    exact absurd (hmul ▸ hRprime) hnotprime
  have hge2 : 2 ≤ N / R := by
    have h1 : 0 < N / R := Nat.div_pos hle hRpos
    omega
  calc 2 * R ≤ (N / R) * R := Nat.mul_le_mul_right R hge2
    _ = R * (N / R) := Nat.mul_comm _ _
    _ = N := Nat.mul_div_cancel' hdvd
