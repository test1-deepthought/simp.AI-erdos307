theorem odd_branch_two_element_extremal_window (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s))
    (hk : 12 ≤ m.primeFactors.card) : 3 ^ 12 ≤ m ∧ 5 * m ≤ 3 * m ^ 2 := by
  constructor
  · have hmul : Odd (q1 * q2) := hodd1.mul hodd2
    have hmodd : Odd m := by
      obtain ⟨t, ht⟩ := hmul
      refine ⟨t - (∑ s ∈ m.primeFactors, m / s), ?_⟩
      omega
    have hge : ∀ p ∈ m.primeFactors, 3 ≤ p := by
      intro p hp
      have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hp2 : 2 ≤ p := hpprime.two_le
      have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      rcases eq_or_ne p 2 with h2 | h2
      · subst h2
        obtain ⟨t, ht⟩ := hmodd
        obtain ⟨c, hc⟩ := hdvd
        omega
      · omega
    have hprod : ∏ p ∈ m.primeFactors, (3 : ℕ) ≤ ∏ p ∈ m.primeFactors, p := by
      apply Finset.prod_le_prod
      intro p hp
      exact hge p hp
    have hval : ∏ p ∈ m.primeFactors, (3 : ℕ) = 3 ^ m.primeFactors.card := by simp
    have hpow : (3 : ℕ) ^ 12 ≤ 3 ^ m.primeFactors.card :=
      Nat.pow_le_pow_right (by norm_num) hk
    have hN : m = ∏ p ∈ m.primeFactors, p := by
      have hne0 : m ≠ 0 := hsqm.ne_zero
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hne0]
      apply Finset.prod_congr rfl
      intro p hp
      have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      rw [Nat.factorization_eq_one_of_squarefree hsqm hpprime hpdvd]
      simp
    rw [hN]
    calc (3 : ℕ) ^ 12 ≤ 3 ^ m.primeFactors.card := hpow
      _ = ∏ p ∈ m.primeFactors, (3 : ℕ) := hval.symm
      _ ≤ ∏ p ∈ m.primeFactors, p := hprod
  · nlinarith [hm]
