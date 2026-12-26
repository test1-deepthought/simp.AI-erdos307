theorem cycle_two_element_side (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hcard : N.primeFactors.card = 2) :
    ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 ≠ q2 ∧ N = q1 * q2 ∧ M = q1 + q2 := by
  obtain ⟨q1, q2, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hq1mem : q1 ∈ N.primeFactors := by rw [hset]; simp
  have hq2mem : q2 ∈ N.primeFactors := by rw [hset]; simp
  have hq1 : Nat.Prime q1 := Nat.prime_of_mem_primeFactors hq1mem
  have hq2 : Nat.Prime q2 := Nat.prime_of_mem_primeFactors hq2mem
  have hprod : N = q1 * q2 := by
    have h := Nat.prod_primeFactors_of_squarefree hsq
    rw [hset, Finset.prod_pair hne] at h
    simpa using h.symm
  have hdiv1 : N / q1 = q2 := by
    rw [hprod, Nat.mul_div_cancel_left q2 hq1.pos]
  have hdiv2 : N / q2 = q1 := by
    rw [hprod, mul_comm, Nat.mul_div_cancel_left q1 hq2.pos]
  have hsum : (∑ r ∈ N.primeFactors, N / r) = q1 + q2 := by
    rw [hset, Finset.sum_pair hne, hdiv1, hdiv2, add_comm]
  exact ⟨q1, q2, hq1, hq2, hne, hprod, by rw [← hsum]; exact hNM.symm⟩

theorem two_element_side_small_prime_bound (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqN : Squarefree N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) :
    ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 < q2 ∧ M = q1 + q2 ∧ N = q1 * q2 ∧
      q1 * M < 2 * N := by
  obtain ⟨q1, q2, hq1p, hq2p, hne, hNprod, hMsum⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcardN
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨q1, q2, hq1p, hq2p, h, hMsum, hNprod, ?_⟩
    have hpos : 0 < q1 := hq1p.pos
    rw [hMsum, hNprod]
    nlinarith
  · refine ⟨q2, q1, hq2p, hq1p, h, by omega, by rw [hNprod, mul_comm], ?_⟩
    have hpos : 0 < q2 := hq2p.pos
    have hM' : M = q2 + q1 := by omega
    have hN' : N = q2 * q1 := by rw [hNprod, mul_comm]
    rw [hM', hN']
    nlinarith
