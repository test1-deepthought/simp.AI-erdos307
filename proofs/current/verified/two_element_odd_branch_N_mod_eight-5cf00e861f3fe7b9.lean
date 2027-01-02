-- simp.AI include begin: two_element_side_odd_shape sha256=d48c520f311094c07d0f5a801964eb7dfe293465ee804a0bd88edfa624ad861c
theorem squarefree_even_mod_four : ∀ n : ℕ, Squarefree n → Even n → n % 4 = 2 := by
  intro n hsq hev
  obtain ⟨m, hm⟩ := hev
  rw [hm] at hsq ⊢
  have h2 : ¬ (2 * 2 ∣ m + m) :=
    (Nat.squarefree_iff_prime_squarefree.mp hsq) 2 (by norm_num)
  have hm2 : ¬ (2 ∣ m) := by
    intro h
    apply h2
    obtain ⟨k, rfl⟩ := h
    exact ⟨k, by ring⟩
  omega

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

theorem two_element_side_odd_shape (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcard : N.primeFactors.card = 2) (hodd : ∀ q ∈ N.primeFactors, q ≠ 2) :
    M % 4 = 2 ∧ ∃ s : ℕ, M ^ 2 = 4 * N + s ^ 2 ∧ s % 4 = 0 := by
  obtain ⟨q1, q2, hq1, hq2, hne, hN, hM⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcard
  have hdvd1 : q1 ∣ N := by rw [hN]; exact dvd_mul_right q1 q2
  have hdvd2 : q2 ∣ N := by rw [hN]; exact dvd_mul_left q2 q1
  have hNpos : N ≠ 0 := by rw [hN]; exact Nat.mul_ne_zero hq1.ne_zero hq2.ne_zero
  have hmem1 : q1 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq1, hdvd1, hNpos⟩
  have hmem2 : q2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq2, hdvd2, hNpos⟩
  have hq1ne2 : q1 ≠ 2 := hodd q1 hmem1
  have hq2ne2 : q2 ≠ 2 := hodd q2 hmem2
  have ho1 : Odd q1 := hq1.odd_of_ne_two hq1ne2
  have ho2 : Odd q2 := hq2.odd_of_ne_two hq2ne2
  have hevM : Even M := by rw [hM]; exact Odd.add_odd ho1 ho2
  have hM4 : M % 4 = 2 := squarefree_even_mod_four M hsqM hevM
  have hsum : (q1 + q2) % 4 = 2 := by rw [← hM]; exact hM4
  have hq1odd : q1 % 2 = 1 := by
    obtain ⟨k, hk⟩ := ho1; omega
  have hq2odd : q2 % 2 = 1 := by
    obtain ⟨k, hk⟩ := ho2; omega
  have hmod : q1 % 4 = q2 % 4 := by omega
  refine ⟨hM4, ?_⟩
  by_cases hle : q1 ≤ q2
  · refine ⟨q2 - q1, ?_, ?_⟩
    · rw [hN, hM]
      have hsub : q2 - q1 + q1 = q2 := Nat.sub_add_cancel hle
      nlinarith
    · omega
  · refine ⟨q1 - q2, ?_, ?_⟩
    · rw [hN, hM]
      have hsub : q1 - q2 + q2 = q1 := Nat.sub_add_cancel (by omega)
      nlinarith
    · omega
-- simp.AI include end: two_element_side_odd_shape

theorem two_element_odd_branch_N_mod_eight (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcard : N.primeFactors.card = 2)
    (hodd : ∀ q ∈ N.primeFactors, q ≠ 2) : N % 8 = 1 ∨ N % 8 = 5 := by
  obtain ⟨hM4, _⟩ := two_element_side_odd_shape M N hM hN hsqM hsqN hNM hcard hodd
  obtain ⟨q1, q2, hp1, hp2, hne, hNq, hMq⟩ := cycle_two_element_side M N hM hN hsqN hNM hcard
  have hq1mem : q1 ∈ N.primeFactors := by
    rw [hNq]
    exact Nat.mem_primeFactors.mpr ⟨hp1, ⟨q2, rfl⟩, by omega⟩
  have hq2mem : q2 ∈ N.primeFactors := by
    rw [hNq]
    exact Nat.mem_primeFactors.mpr ⟨hp2, ⟨q1, mul_comm q1 q2⟩, by omega⟩
  have hodd1 : q1 % 2 = 1 := by
    rcases hp1.eq_two_or_odd with h | h
    · exact absurd h (hodd q1 hq1mem)
    · exact h
  have hodd2 : q2 % 2 = 1 := by
    rcases hp2.eq_two_or_odd with h | h
    · exact absurd h (hodd q2 hq2mem)
    · exact h
  rw [hMq, Nat.add_mod] at hM4
  rw [hNq]
  have h4a : q1 % 4 = 1 ∨ q1 % 4 = 3 := by omega
  have h4b : q2 % 4 = 1 ∨ q2 % 4 = 3 := by omega
  rcases h4a with h1 | h1 <;> rcases h4b with h2 | h2
  · have h8a : q1 % 8 = 1 ∨ q1 % 8 = 5 := by omega
    have h8b : q2 % 8 = 1 ∨ q2 % 8 = 5 := by omega
    rcases h8a with h1' | h1' <;> rcases h8b with h2' | h2' <;>
      rw [Nat.mul_mod, h1', h2'] <;> simp
  · rw [h1, h2] at hM4
    norm_num at hM4
  · rw [h1, h2] at hM4
    norm_num at hM4
  · have h8a : q1 % 8 = 3 ∨ q1 % 8 = 7 := by omega
    have h8b : q2 % 8 = 3 ∨ q2 % 8 = 7 := by omega
    rcases h8a with h1' | h1' <;> rcases h8b with h2' | h2' <;>
      rw [Nat.mul_mod, h1', h2'] <;> simp
