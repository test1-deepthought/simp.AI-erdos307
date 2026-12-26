theorem odd_branch_mod8_least_prime_congruence (m q1 q2 : ℕ) (hm : 2 ≤ m) (hodd : Odd m) (hsq : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : (q1 * q2) % 8 = (m + 2 * (∑ r ∈ m.primeFactors, m / r)) % 8 ∧ ((∑ r ∈ m.primeFactors, (r : ℤ)) - (m.primeFactors.card : ℤ)) % 2 = 0 := by
  have h1 : (q1 * q2) % 8 = (m + 2 * (∑ r ∈ m.primeFactors, m / r)) % 8 := by rw [hsplit]
  have hpr : ∀ r ∈ m.primeFactors, Odd r := by
    intro r hr
    have hpr' : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := by
      intro h2
      have hdvd : 2 ∣ m := h2 ▸ Nat.dvd_of_mem_primeFactors hr
      rcases hdvd with ⟨d, hd⟩
      rcases hodd with ⟨t, ht⟩
      omega
    exact hpr'.odd_of_ne_two hr2
  have hpar : ∀ S : Finset ℕ, (∀ r ∈ S, Odd r) → ((∑ r ∈ S, (r : ℤ)) - (S.card : ℤ)) % 2 = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
        intro hoddS
        have haodd : Odd a := hoddS a (Finset.mem_insert_self a S)
        have hSodd : ∀ r ∈ S, Odd r := by
          intro r hr
          exact hoddS r (Finset.mem_insert_of_mem hr)
        have ihS := ih hSodd
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        rcases haodd with ⟨k, hk⟩
        rw [hk]
        push_cast
        omega
  exact ⟨h1, hpar m.primeFactors hpr⟩