theorem cycle_card_strict_decrease_oriented (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    M.primeFactors.card < N ∧ N.primeFactors.card < M := by
  have key : ∀ (A B : ℕ), 2 ≤ A → 2 ≤ B → Squarefree A →
      (∑ p ∈ A.primeFactors, A / p) = B → A.primeFactors.card < B := by
    intro A B hA hB hsq hAB
    have hne : A.primeFactors.Nonempty := by
      rw [Nat.nonempty_primeFactors]; omega
    have hk2 : 2 ≤ A.primeFactors.card := by
      rcases Nat.lt_or_ge A.primeFactors.card 2 with hlt | hge
      · have hk1 : A.primeFactors.card = 1 := by
          have hp0 : 0 < A.primeFactors.card := Finset.card_pos.mpr hne
          omega
        obtain ⟨p, hpS⟩ := Finset.card_eq_one.mp hk1
        have hprod : ∏ q ∈ A.primeFactors, q = A := Nat.prod_primeFactors_of_squarefree hsq
        have hpA : A = p := by rw [← hprod, hpS]; simp
        have hsum : (∑ q ∈ A.primeFactors, A / q) = A / p := by rw [hpS]; simp
        rw [hsum, hpA] at hAB
        have hp0 : 0 < p := by omega
        rw [Nat.div_self hp0] at hAB
        omega
      · exact hge
    have hterm1 : ∀ p ∈ A.primeFactors, 1 ≤ A / p := by
      intro p hp
      have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
      have hpdvd : p ∣ A := (Nat.mem_primeFactors.mp hp).2.1
      exact Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hpp.pos
    have hterm2 : ∀ p ∈ A.primeFactors, 2 ≤ A / p := by
      intro p hp
      have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
      have hprod : ∏ q ∈ A.primeFactors, q = A := Nat.prod_primeFactors_of_squarefree hsq
      have hmul : p * ∏ q ∈ A.primeFactors.erase p, q = A := by
        have h := Finset.mul_prod_erase A.primeFactors id hp
        simp only [id] at h
        rw [h]
        exact hprod
      have hX : 2 ≤ ∏ q ∈ A.primeFactors.erase p, q := by
        have hcard : (A.primeFactors.erase p).card = A.primeFactors.card - 1 :=
          Finset.card_erase_of_mem hp
        have hc1 : 0 < (A.primeFactors.erase p).card := by rw [hcard]; omega
        obtain ⟨q0, hq0⟩ := Finset.card_pos.mp hc1
        have hall1 : ∀ q ∈ A.primeFactors.erase p, 1 ≤ q := by
          intro q hq
          have hq' := Finset.mem_of_mem_erase hq
          have h2 := (Nat.mem_primeFactors.mp hq').1.two_le
          omega
        have hle := Finset.single_le_prod (f := id) hall1 hq0
        have hq0ge : 2 ≤ q0 := by
          have hq' := Finset.mem_of_mem_erase hq0
          exact (Nat.mem_primeFactors.mp hq').1.two_le
        simp at hle
        omega
      have heq : A / p = ∏ q ∈ A.primeFactors.erase p, q := by
        have hc := Nat.mul_div_cancel_left (∏ q ∈ A.primeFactors.erase p, q) hpp.pos
        rwa [hmul] at hc
      rw [heq]
      exact hX
    obtain ⟨p0, hp0⟩ := hne
    have hstrict : ∑ x ∈ A.primeFactors, (1 : ℕ) < ∑ x ∈ A.primeFactors, A / x :=
      Finset.sum_lt_sum hterm1 ⟨p0, hp0, by have := hterm2 p0 hp0; omega⟩
    rw [hAB] at hstrict
    have hsum1 : (∑ x ∈ A.primeFactors, (1 : ℕ)) = A.primeFactors.card := by simp
    rw [hsum1] at hstrict
    exact hstrict
  exact ⟨key M N hM hN hsqM hMN, key N M hN hM hsqN hNM⟩