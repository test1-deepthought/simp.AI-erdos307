
theorem giuga_branch_cofactor_class_relation (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (hsq : Squarefree M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (M % 4 = 1 →
      (M.primeFactors.filter (fun p => (M / p) % 4 = 3)).card =
        (M.primeFactors.filter (fun p => p % 4 = 3)).card) ∧
    (M % 4 = 3 →
      (M.primeFactors.filter (fun p => (M / p) % 4 = 3)).card =
        M.primeFactors.card - (M.primeFactors.filter (fun p => p % 4 = 3)).card) := by
  have odd_mod4 : ∀ n : ℕ, Odd n → n % 4 = 1 ∨ n % 4 = 3 := by
    intro n hn
    rcases hn with ⟨k, rfl⟩
    rcases Nat.even_or_odd k with hk | hk
    · rcases hk with ⟨a, rfl⟩
      left
      omega
    · rcases hk with ⟨a, rfl⟩
      right
      omega
  have hpodd : ∀ p ∈ M.primeFactors, Odd p := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpprime, hpdvd, _⟩
    rcases hpprime.eq_two_or_odd with h2 | ho
    · subst p
      rcases hodd with ⟨k, hk⟩
      rcases hpdvd with ⟨t, ht⟩
      omega
    · exact Nat.odd_iff.mpr ho
  have hp4 : ∀ p ∈ M.primeFactors, p % 4 = 1 ∨ p % 4 = 3 := by
    intro p hp
    exact odd_mod4 p (hpodd p hp)
  have hcof : ∀ p ∈ M.primeFactors, (M / p) % 4 = (M * p) % 4 := by
    intro p hp
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hmul : p * (M / p) = M := Nat.mul_div_cancel' hpdvd
    have hxlt : (M / p) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hMlt : M % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hmod : (p * (M / p)) % 4 = ((p % 4) * ((M / p) % 4)) % 4 := Nat.mul_mod p (M / p) 4
    have hmod2 : (M * p) % 4 = ((M % 4) * (p % 4)) % 4 := Nat.mul_mod M p 4
    have hMleft : (p * (M / p)) % 4 = M % 4 := by rw [hmul]
    rcases hp4 p hp with hp1 | hp3
    · have hleft : (1 * ((M / p) % 4)) % 4 = (M / p) % 4 := by
        rw [one_mul]
        exact Nat.mod_eq_of_lt hxlt
      have hm1 : M % 4 = (M / p) % 4 := by
        rw [← hMleft, hmod, hp1]
        exact hleft
      have hm2 : (M * p) % 4 = M % 4 := by
        rw [hmod2, hp1]
        simp
      exact hm1.symm.trans hm2.symm
    · have hm1 : (M / p) % 4 = (3 * (M % 4)) % 4 := by
        have h1 : (3 * ((M / p) % 4)) % 4 = M % 4 := by
          rw [← hMleft, hmod, hp3]
        have h2 : (3 * ((3 * ((M / p) % 4)) % 4)) % 4 = (3 * (M % 4)) % 4 := by
          rw [h1]
        have h3 : (3 * ((3 * ((M / p) % 4)) % 4)) % 4 = (M / p) % 4 := by
          have hx := Nat.mod_eq_of_lt hxlt
          norm_num [Nat.mul_mod] at h2 ⊢
          omega
        exact h3.symm.trans h2
      have hm2 : (M * p) % 4 = (3 * (M % 4)) % 4 := by
        rw [hmod2, hp3, Nat.mul_comm (M % 4) 3]
      exact hm1.trans hm2.symm
  constructor
  · intro hM1
    have hpred : ∀ p ∈ M.primeFactors, ((M / p) % 4 = 3 ↔ p % 4 = 3) := by
      intro p hp
      rw [hcof p hp, Nat.mul_mod, hM1]
      rcases hp4 p hp with hp1 | hp3
      · rw [hp1]
      · rw [hp3]
    have hfilter : M.primeFactors.filter (fun p => (M / p) % 4 = 3) =
        M.primeFactors.filter (fun p => p % 4 = 3) := by
      apply Finset.ext
      intro p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, h3⟩
        exact ⟨hp, (hpred p hp).mp h3⟩
      · rintro ⟨hp, h3⟩
        exact ⟨hp, (hpred p hp).mpr h3⟩
    rw [hfilter]
  · intro hM3
    have hpred : ∀ p ∈ M.primeFactors, ((M / p) % 4 = 3 ↔ p % 4 = 1) := by
      intro p hp
      rw [hcof p hp, Nat.mul_mod, hM3]
      rcases hp4 p hp with hp1 | hp3
      · rw [hp1]
        norm_num
      · rw [hp3]
        norm_num
    have hfilter1 : M.primeFactors.filter (fun p => (M / p) % 4 = 3) =
        M.primeFactors.filter (fun p => p % 4 = 1) := by
      apply Finset.ext
      intro p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, h3⟩
        exact ⟨hp, (hpred p hp).mp h3⟩
      · rintro ⟨hp, h1⟩
        exact ⟨hp, (hpred p hp).mpr h1⟩
    have hfilter2 : M.primeFactors.filter (fun p => p % 4 = 1) =
        M.primeFactors.filter (fun p => ¬ p % 4 = 3) := by
      apply Finset.ext
      intro p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, h1⟩
        refine ⟨hp, ?_⟩
        omega
      · rintro ⟨hp, hn3⟩
        refine ⟨hp, ?_⟩
        rcases hp4 p hp with hp1 | hp3
        · exact hp1
        · exact absurd hp3 hn3
    have hsum := Finset.card_filter_add_card_filter_not (s := M.primeFactors)
      (p := fun p => p % 4 = 3)
    rw [hfilter1, hfilter2]
    omega
