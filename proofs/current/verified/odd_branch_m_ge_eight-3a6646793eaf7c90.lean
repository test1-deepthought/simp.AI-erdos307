theorem pow_two_le_prod_primes (s : Finset ℕ) (h : ∀ p ∈ s, 2 ≤ p) : 2 ^ s.card ≤ ∏ p ∈ s, p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha2 : 2 ≤ a := h a (Finset.mem_insert_self a s)
      have hs : ∀ p ∈ s, 2 ≤ p := fun p hp => h p (Finset.mem_insert_of_mem hp)
      have hih := ih hs
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
      calc 2 ^ s.card * 2 ≤ (∏ p ∈ s, p) * a := Nat.mul_le_mul hih ha2
        _ = a * ∏ p ∈ s, p := Nat.mul_comm _ _

theorem odd_branch_m_ge_eight (m q1 q2 : ℕ) (hMfac : q1 + q2 = 2 * m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2) (hle : q1 ≤ q2) (hk : 9 ≤ (m.primeFactors).card) : 256 ≤ m := by
  have hdvd : ∏ p ∈ m.primeFactors, p ∣ m := Nat.prod_primeFactors_dvd m
  obtain ⟨k, hkm⟩ := hdvd
  have hprod : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := by
    apply pow_two_le_prod_primes
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).1.two_le
  have hpow : 2 ^ 9 ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hk
  have h512 : 512 ≤ ∏ p ∈ m.primeFactors, p := le_trans hpow hprod
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst hk0
    rw [Nat.mul_zero] at hkm
    subst hkm
    simp at hk
  have : ∏ p ∈ m.primeFactors, p ≤ (∏ p ∈ m.primeFactors, p) * k := Nat.le_mul_of_pos_right _ hkpos
  omega
