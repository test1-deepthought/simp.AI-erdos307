theorem odd_branch_excess5b (m q1 q2 : ℕ) (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : 5 * m ≤ 2 * (∑ r ∈ m.primeFactors, m / r) + 9 := by
  have hq13 : 3 ≤ q1 := by
    have h2 := hq1.two_le
    have hne2 : q1 ≠ 2 := by
      intro h
      rw [h] at hodd1
      obtain ⟨k, hk⟩ := hodd1
      omega
    omega
  have hq23 : 3 ≤ q2 := by
    have h2 := hq2.two_le
    have hne2 : q2 ≠ 2 := by
      intro h
      rw [h] at hodd2
      obtain ⟨k, hk⟩ := hodd2
      omega
    omega
  have hmain : 6 * m ≤ q1 * q2 + 9 := by
    have hZ : (6 * (m : ℤ)) ≤ (q1 : ℤ) * (q2 : ℤ) + 9 := by
      have h1 : (3 : ℤ) ≤ (q1 : ℤ) := by exact_mod_cast hq13
      have h2 : (3 : ℤ) ≤ (q2 : ℤ) := by exact_mod_cast hq23
      have hsum : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hMfac
      have hfac : (0 : ℤ) ≤ ((q1 : ℤ) - 3) * ((q2 : ℤ) - 3) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [hfac, hsum]
    exact_mod_cast hZ
  omega

theorem odd_branch_size_floor_nosqfree (m : ℕ) (hm : 2 ≤ m) (hk : 12 ≤ m.primeFactors.card) :
    (3 ^ 12 : ℕ) ≤ m := by
  set A := m.primeFactors.filter (fun p => p ≤ 3) with hAdef
  have hqs : ∀ p ∈ m.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hAsub : A ⊆ m.primeFactors := Finset.filter_subset _ _
  have hAcard : A.card ≤ 2 := by
    have hsub : A ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      rw [hAdef, Finset.mem_filter] at hp
      obtain ⟨hpS, hle⟩ := hp
      have h2 := (hqs p hpS).two_le
      have : p = 2 ∨ p = 3 := by omega
      simp [this]
    have h := Finset.card_le_card hsub
    simpa using h
  have hBcard : 10 ≤ (m.primeFactors \ A).card := by
    have h1 : (m.primeFactors \ A).card = m.primeFactors.card - (A ∩ m.primeFactors).card :=
      Finset.card_sdiff
    have h2 : A ∩ m.primeFactors = A := Finset.inter_eq_left.mpr hAsub
    rw [h1, h2]
    omega
  have hge5 : ∀ p ∈ m.primeFactors \ A, 5 ≤ p := by
    intro p hp
    rw [Finset.mem_sdiff, hAdef, Finset.mem_filter] at hp
    obtain ⟨hpS, hnot⟩ := hp
    have hprime := hqs p hpS
    have h2 := hprime.two_le
    have h4 : 4 ≤ p := by
      by_contra hlt
      exact hnot ⟨hpS, by omega⟩
    have hne2 : p ≠ 2 := by omega
    have hodd' := hprime.odd_of_ne_two hne2
    obtain ⟨k, hk'⟩ := hodd'
    omega
  have hB : 5 ^ 10 ≤ ∏ p ∈ m.primeFactors \ A, p := by
    have h1 : ∏ p ∈ m.primeFactors \ A, (5 : ℕ) ≤ ∏ p ∈ m.primeFactors \ A, p :=
      Finset.prod_le_prod' hge5
    rw [Finset.prod_const] at h1
    have h2 : (5 : ℕ) ^ 10 ≤ 5 ^ (m.primeFactors \ A).card :=
      Nat.pow_le_pow_right (by norm_num) hBcard
    omega
  have hApos : 0 < ∏ p ∈ A, p := by
    refine Finset.prod_pos ?_
    intro p hp
    exact (hqs p (hAsub hp)).pos
  have hprod_split : ∏ p ∈ m.primeFactors, p = (∏ p ∈ m.primeFactors \ A, p) * (∏ p ∈ A, p) := by
    rw [Finset.prod_sdiff hAsub]
  have hdvd : ∏ p ∈ m.primeFactors, p ∣ m := Nat.prod_primeFactors_dvd m
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.mul_zero] at hk
      omega
    · exact h
  have hlem : ∏ p ∈ m.primeFactors, p ≤ m := by
    calc ∏ p ∈ m.primeFactors, p = (∏ p ∈ m.primeFactors, p) * 1 := by rw [Nat.mul_one]
      _ ≤ (∏ p ∈ m.primeFactors, p) * k := Nat.mul_le_mul_left _ hk1
      _ = m := hk.symm
  have hA1 : 1 ≤ ∏ p ∈ A, p := hApos
  calc (3 ^ 12 : ℕ) ≤ 5 ^ 10 := by norm_num
    _ ≤ (∏ p ∈ m.primeFactors \ A, p) * (∏ p ∈ A, p) := by
        have h := Nat.mul_le_mul_left (∏ p ∈ m.primeFactors \ A, p) hA1
        rw [Nat.mul_one] at h
        exact le_trans hB h
    _ = ∏ p ∈ m.primeFactors, p := hprod_split.symm
    _ ≤ m := hlem

theorem odd_branch_square_split_archimedean (m q1 q2 : ℕ) (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) (hk : 12 ≤ m.primeFactors.card) : (3 ^ 12 : ℕ) ≤ m ∧ 5 * m ≤ 2 * (∑ r ∈ m.primeFactors, m / r) + 9 := by
  exact ⟨odd_branch_size_floor_nosqfree m hm hk,
    odd_branch_excess5b m q1 q2 hm hq1 hq2 hodd1 hodd2 hne hMfac hsplit⟩
