import Mathlib

-- simp.AI include begin: cycle_side_primeFactors_nonempty sha256=b6a2aac6683c380ced532798e5340ec7b16e600eef42dceae011d402a2c9cb63
theorem cycle_side_primeFactors_nonempty (M : ℕ) (hM : 2 ≤ M) : M.primeFactors.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  rcases Nat.primeFactors_eq_empty.mp h with h0 | h1
  · omega
  · omega
-- simp.AI include end: cycle_side_primeFactors_nonempty

-- simp.AI include begin: cycle_largest_prime_card_mul sha256=8f0a110a5093ee67d605baa90a371b9a07d8f6359c1af51de7b6ed6dd2d51823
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

-- simp.AI include begin: cycle_largest_prime_card_ge_three_size sha256=2517481912fb4135ee3a23bcb9b5a465bb0f974f763777a74ac4744d6191ccb8
-- simp.AI include begin: cycle_side_primeFactors_nonempty sha256=b6a2aac6683c380ced532798e5340ec7b16e600eef42dceae011d402a2c9cb63
theorem cycle_largest_prime_card_ge_three_size (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcard : 3 ≤ N.primeFactors.card) :
    6 * N.primeFactors.max' (cycle_side_primeFactors_nonempty N hN) ≤ N := by
  have hne : N.primeFactors.Nonempty := cycle_side_primeFactors_nonempty N hN
  set R := N.primeFactors.max' hne with hRdef
  have hRmem : R ∈ N.primeFactors := Finset.max'_mem _ _
  have hRprime : Nat.Prime R := Nat.prime_of_mem_primeFactors hRmem
  have hRdvd : R ∣ N := Nat.dvd_of_mem_primeFactors hRmem
  have hTcard : 2 ≤ (N.primeFactors.erase R).card := by
    rw [Finset.card_erase_of_mem hRmem]
    omega
  obtain ⟨q1, hq1⟩ := Finset.card_pos.mp (by omega : 0 < (N.primeFactors.erase R).card)
  have hcard2 : 0 < ((N.primeFactors.erase R).erase q1).card := by
    rw [Finset.card_erase_of_mem hq1]
    omega
  obtain ⟨q2, hq2⟩ := Finset.card_pos.mp hcard2
  obtain ⟨hq1neR, hq1mem⟩ := Finset.mem_erase.mp hq1
  obtain ⟨hq2neq1, hq2T⟩ := Finset.mem_erase.mp hq2
  obtain ⟨hq2neR, hq2mem⟩ := Finset.mem_erase.mp hq2T
  have hq1prime : Nat.Prime q1 := Nat.prime_of_mem_primeFactors hq1mem
  have hq2prime : Nat.Prime q2 := Nat.prime_of_mem_primeFactors hq2mem
  have hq1dvd : q1 ∣ N := Nat.dvd_of_mem_primeFactors hq1mem
  have hq2dvd : q2 ∣ N := Nat.dvd_of_mem_primeFactors hq2mem
  have hprod6 : 6 ≤ q1 * q2 := by
    have h1 : 2 ≤ q1 := hq1prime.two_le
    have h2 : 2 ≤ q2 := hq2prime.two_le
    have hne12 : q1 ≠ q2 := fun h => hq2neq1 h.symm
    by_cases h3 : 3 ≤ q1
    · have hle : 3 * 2 ≤ q1 * q2 := Nat.mul_le_mul h3 h2
      omega
    · have hq1eq2 : q1 = 2 := by omega
      have hq2ge3 : 3 ≤ q2 := by
        by_cases h : 3 ≤ q2
        · exact h
        · omega
      have hle : 3 * 2 ≤ q2 * q1 := Nat.mul_le_mul hq2ge3 (by omega : 2 ≤ q1)
      have hle' : 6 ≤ q2 * q1 := by omega
      rwa [mul_comm q2 q1] at hle'
  have hcopR1 : Nat.Coprime R q1 :=
    (Nat.coprime_primes hRprime hq1prime).mpr (fun h => hq1neR h.symm)
  have hcopR2 : Nat.Coprime R q2 :=
    (Nat.coprime_primes hRprime hq2prime).mpr (fun h => hq2neR h.symm)
  have hcop12 : Nat.Coprime q1 q2 :=
    (Nat.coprime_primes hq1prime hq2prime).mpr (fun h => hq2neq1 h.symm)
  have hdiv1 : R * q1 ∣ N := hcopR1.mul_dvd_of_dvd_of_dvd hRdvd hq1dvd
  have hcopRq1 : Nat.Coprime (R * q1) q2 := by
    have h : Nat.Coprime q2 (R * q1) := hcopR2.symm.mul_right hcop12.symm
    exact h.symm
  have hdiv : R * q1 * q2 ∣ N := hcopRq1.mul_dvd_of_dvd_of_dvd hdiv1 hq2dvd
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    by_contra hcon
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have hkup : R * q1 * q2 ≤ (R * q1 * q2) * k := by
    have := Nat.mul_le_mul_left (R * q1 * q2) (by omega : 1 ≤ k)
    simpa using this
  calc 6 * R = R * 6 := by ring
    _ ≤ R * (q1 * q2) := Nat.mul_le_mul_left R hprod6
    _ = R * q1 * q2 := by ring
    _ ≤ (R * q1 * q2) * k := hkup
    _ = N := hk.symm
-- simp.AI include end: cycle_largest_prime_card_ge_three_size

theorem cycle_largest_prime_card_ge_three_mul_six_le (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcard : 3 ≤ N.primeFactors.card) :
    6 * N.primeFactors.card ≤ M := by
  set R := N.primeFactors.max' (cycle_side_primeFactors_nonempty N hN) with hRdef
  have hmul : N.primeFactors.card * N ≤ R * M :=
    cycle_largest_prime_card_mul M N hN hNM
  have hsize : 6 * R ≤ N :=
    cycle_largest_prime_card_ge_three_size M N hM hN hNM hcard
  have hRmem : R ∈ N.primeFactors := Finset.max'_mem _ _
  have hRpos : 0 < R := (Nat.prime_of_mem_primeFactors hRmem).pos
  have h1 : N.primeFactors.card * (6 * R) ≤ N.primeFactors.card * N :=
    Nat.mul_le_mul_left N.primeFactors.card hsize
  have h2 : N.primeFactors.card * (6 * R) = 6 * N.primeFactors.card * R := by ring
  have h3 : 6 * N.primeFactors.card * R ≤ R * M := by
    rw [← h2]
    exact le_trans h1 hmul
  have h4 : R * (6 * N.primeFactors.card) ≤ R * M := by
    have hcomm : R * (6 * N.primeFactors.card) = 6 * N.primeFactors.card * R := by ring
    rw [hcomm]
    exact h3
  exact Nat.le_of_mul_le_mul_left h4 hRpos
