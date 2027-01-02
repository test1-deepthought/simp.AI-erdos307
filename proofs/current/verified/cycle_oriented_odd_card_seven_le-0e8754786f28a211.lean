import Mathlib

-- simp.AI include begin: cycle_oriented_card_seven_le sha256=fb7ed1db1a8d962d36675926b6550a11ef44281df5f2f88fec79927acf24b9cd
-- simp.AI include begin: cycle_side_primeFactors_nonempty sha256=b6a2aac6683c380ced532798e5340ec7b16e600eef42dceae011d402a2c9cb63
theorem cycle_side_primeFactors_nonempty (M : ℕ) (hM : 2 ≤ M) : M.primeFactors.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  rcases Nat.primeFactors_eq_empty.mp h with h0 | h1
  · omega
  · omega
-- simp.AI include end: cycle_side_primeFactors_nonempty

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

theorem cycle_oriented_card_seven_le (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcard : 3 ≤ N.primeFactors.card) :
    7 * N.primeFactors.card ≤ M + 1 := by
  set R := N.primeFactors.max' (cycle_side_primeFactors_nonempty N hN) with hRdef
  set C := N / R with hCdef
  have hRmem : R ∈ N.primeFactors := Finset.max'_mem _ _
  have hRprime : Nat.Prime R := Nat.prime_of_mem_primeFactors hRmem
  have hRdvd : R ∣ N := Nat.dvd_of_mem_primeFactors hRmem
  have hRpos : 0 < R := hRprime.pos
  have hRmax : ∀ q ∈ N.primeFactors, q ≤ R := fun q hq => Finset.le_max' _ _ hq
  have hCmulR : C * R = N := by
    rw [hCdef]
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' hRdvd
  have hCpos : 0 < C := by
    by_contra h
    have hC0 : C = 0 := Nat.eq_zero_of_not_pos h
    have hN0 : N = 0 := by rw [← hCmulR, hC0, zero_mul]
    omega
  have hErase : ∀ q ∈ N.primeFactors.erase R, C + 1 ≤ N / q := by
    intro q hq
    have hqmem : q ∈ N.primeFactors := (Finset.mem_erase.mp hq).2
    have hqneR : q ≠ R := (Finset.mem_erase.mp hq).1
    have hqle : q ≤ R := hRmax q hqmem
    have hqlt : q < R := lt_of_le_of_ne hqle hqneR
    have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hqmem
    have hqpos : 0 < q := hqprime.pos
    have hqdiv : q ∣ N := Nat.dvd_of_mem_primeFactors hqmem
    have hqmul : (N / q) * q = N := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_cancel' hqdiv
    have hqCpos : 0 < N / q := by
      by_contra h
      have hq0 : N / q = 0 := Nat.eq_zero_of_not_pos h
      have hN0 : N = 0 := by rw [← hqmul, hq0, zero_mul]
      omega
    have hCle : C ≤ N / q := by
      rw [hCdef]
      exact Nat.div_le_div_left hqle hqpos
    have hCne : C ≠ N / q := by
      intro heq
      have h1 : (N / q) * R = N := by
        rw [← heq]
        exact hCmulR
      have h2 : (N / q) * q = N := hqmul
      have hprod : (N / q) * R = (N / q) * q := by rw [h1, h2]
      have hRq : R = q := Nat.eq_of_mul_eq_mul_left hqCpos hprod
      exact hqneR hRq.symm
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hCle hCne)
  have hEraseSum : (N.primeFactors.erase R).card * (C + 1) ≤
      ∑ q ∈ N.primeFactors.erase R, N / q := by
    have h := Finset.sum_le_sum (fun q hq => hErase q hq)
    simpa [Finset.sum_const, smul_eq_mul] using h
  have hEraseCard : (N.primeFactors.erase R).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hRmem
  have hEraseSum' : (N.primeFactors.card - 1) * (C + 1) ≤
      ∑ q ∈ N.primeFactors.erase R, N / q := by
    simpa [hEraseCard] using hEraseSum
  have hsplit : M = C + ∑ q ∈ N.primeFactors.erase R, N / q := by
    rw [← hNM]
    exact (Finset.add_sum_erase N.primeFactors (fun q => N / q) hRmem).symm
  have hMbound : C + (N.primeFactors.card - 1) * (C + 1) ≤ M := by
    calc C + (N.primeFactors.card - 1) * (C + 1)
        ≤ C + ∑ q ∈ N.primeFactors.erase R, N / q := by
          exact Nat.add_le_add_left hEraseSum' C
      _ = M := hsplit.symm
  have hsize : 6 * R ≤ N :=
    cycle_largest_prime_card_ge_three_size M N hM hN hNM hcard
  have h6R : 6 * R ≤ C * R := by
    rw [hCmulR]
    exact hsize
  have hCge6 : 6 ≤ C := Nat.le_of_mul_le_mul_right h6R hRpos
  have halg : C + (N.primeFactors.card - 1) * (C + 1) =
      N.primeFactors.card * C + (N.primeFactors.card - 1) := by
    set b := N.primeFactors.card with hbdef
    set k := b - 1 with hkdef
    have hbk : k + 1 = b := by omega
    calc C + (b - 1) * (C + 1) = C + k * (C + 1) := by rw [hkdef]
      _ = C + (k * C + k) := by rw [Nat.mul_add, Nat.mul_one]
      _ = (k + 1) * C + k := by ring
      _ = b * C + (b - 1) := by rw [hbk, hkdef]
  rw [halg] at hMbound
  have h6b : 6 * N.primeFactors.card ≤ N.primeFactors.card * C := by
    have h : N.primeFactors.card * 6 ≤ N.primeFactors.card * C :=
      Nat.mul_le_mul_left N.primeFactors.card hCge6
    rw [Nat.mul_comm N.primeFactors.card 6] at h
    exact h
  have hlin : 6 * N.primeFactors.card + (N.primeFactors.card - 1) ≤ M := by
    exact le_trans (Nat.add_le_add_right h6b (N.primeFactors.card - 1)) hMbound
  have hb3 : 3 ≤ N.primeFactors.card := hcard
  omega
-- simp.AI include end: cycle_oriented_card_seven_le

-- simp.AI include begin: odd_sum_div_odd_iff_card sha256=6f73e33a36ad96d2a3a50840c1b8452ad31f362b77a49ed1862889144d75750e
theorem odd_sum_div_odd_iff_card (N : ℕ) (hN : Odd N) :
    Odd (∑ q ∈ N.primeFactors, N / q) ↔ Odd N.primeFactors.card := by
  have hfilter : N.primeFactors.filter (fun q => Odd (N / q)) = N.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
    exact (Nat.odd_mul.mp hoddmul).2
  have h := Finset.odd_sum_iff_odd_card_odd (s := N.primeFactors) (f := fun q => N / q)
  simpa [hfilter] using h
-- simp.AI include end: odd_sum_div_odd_iff_card

theorem cycle_oriented_odd_card_seven_le (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcard : 3 ≤ N.primeFactors.card) (hoddN : Odd N) :
    7 * N.primeFactors.card ≤ M := by
  have h7 : 7 * N.primeFactors.card ≤ M + 1 :=
    cycle_oriented_card_seven_le M N hM hN hNM hcard
  have hOddIff : Odd M ↔ Odd N.primeFactors.card := by
    have h := odd_sum_div_odd_iff_card N hoddN
    simpa [hNM] using h
  have hparity : M % 2 = N.primeFactors.card % 2 := by
    by_cases hMO : Odd M
    · have hbO : Odd N.primeFactors.card := hOddIff.mp hMO
      have h1 : M % 2 = 1 := Nat.odd_iff.mp hMO
      have h2 : N.primeFactors.card % 2 = 1 := Nat.odd_iff.mp hbO
      omega
    · have hbNot : ¬ Odd N.primeFactors.card := fun hb => hMO (hOddIff.mpr hb)
      have h1 : M % 2 ≠ 1 := fun h => hMO (Nat.odd_iff.mpr h)
      have h2 : N.primeFactors.card % 2 ≠ 1 := fun h =>
        hbNot (Nat.odd_iff.mpr h)
      omega
  have hne : M + 1 ≠ 7 * N.primeFactors.card := by
    intro heq
    have hmod7 : (7 * N.primeFactors.card) % 2 = N.primeFactors.card % 2 := by
      omega
    have hmodEq : (M + 1) % 2 = (7 * N.primeFactors.card) % 2 := by rw [heq]
    omega
  have hlt : 7 * N.primeFactors.card < M + 1 :=
    lt_of_le_of_ne h7 (Ne.symm hne)
  exact Nat.lt_succ_iff.mp hlt
