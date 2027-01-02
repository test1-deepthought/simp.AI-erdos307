-- odd two-element branch: M mod 8 screen from the parity coupling

-- simp.AI include begin: two_element_odd_branch_card_parity_coupling_cycle sha256=dc386fd2517863f079b1d2193c7b97af435a982379ec7e133d6c7d79c2846c62
-- simp.AI include begin: two_element_odd_branch_N_mod_eight sha256=5cf00e861f3fe7b99bc8c3a816fbbbced014dfb0725a4fb2e58f060e1c84b4b2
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
-- simp.AI include end: two_element_odd_branch_N_mod_eight

-- simp.AI include begin: odd_branch_mod4_witness_residue sha256=0061e28afcf70b8b02b56a96b0aad5a471a694f565b8e227333776363e986ac3
-- corrected mod-4 residue for the odd two-element branch

-- simp.AI include begin: odd_branch_even_deriv_mod4 sha256=f9ae56ebc5431a29781ecee550674ee33f8ab68f16d5dc3103725a2e7d7085c0
-- odd branch: mod-4 residue of the successor side via even_deriv_mod4

-- simp.AI include begin: even_deriv_mod4 sha256=bf2dc9f36011ef61700c7a1ea4f0fe60a50a92a96642298f22c085654089f7a5
theorem even_deriv_mod4 (M : ℕ) (hEven : Even M) (hM : Squarefree M) :
    Nat.ModEq 4 (∑ q ∈ M.primeFactors, M / q)
      (M / 2 + 2 * (M.primeFactors.card - 1)) := by
  have hne : M ≠ 0 := Squarefree.ne_zero hM
  rcases hEven with ⟨U, hMU⟩
  have hM2U : M = 2 * U := by omega
  have hnot4 : ¬ (4 ∣ M) := by
    intro h4
    have hsq : (2 : ℕ) * 2 ∣ M := by simpa using h4
    have hunit : IsUnit (2 : ℕ) := hM 2 hsq
    have h2eq : (2 : ℕ) = 1 := Nat.isUnit_iff.mp hunit
    norm_num at h2eq
  have hUodd : Odd U := by
    rw [← Nat.not_even_iff_odd]
    intro hUeven
    rcases hUeven with ⟨V, hUV⟩
    have h4 : 4 ∣ M := by
      exact ⟨V, by omega⟩
    exact hnot4 h4
  have h2dvd : 2 ∣ M := ⟨U, hM2U⟩
  have h2mem : 2 ∈ M.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, h2dvd, hne⟩
  have hterm : ∀ q ∈ M.primeFactors.erase 2, Nat.ModEq 4 (M / q) 2 := by
    intro q hq
    have hqne : q ≠ 2 := (Finset.mem_erase.mp hq).1
    have hqmem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hqprime : Nat.Prime q := (Nat.mem_primeFactors.mp hqmem).1
    have hqM : q ∣ M := (Nat.mem_primeFactors.mp hqmem).2.1
    have hqodd : Odd q := hqprime.odd_of_ne_two hqne
    have hq2U : q ∣ 2 * U := by simpa [hM2U] using hqM
    have hcop : q.Coprime 2 := (Nat.coprime_two_left.mpr hqodd).symm
    have hqU : q ∣ U := hcop.dvd_of_dvd_mul_left hq2U
    have hMq : M / q = 2 * (U / q) := by
      rw [hM2U, Nat.mul_div_assoc 2 hqU]
    have hprod : q * (U / q) = U := Nat.mul_div_cancel' hqU
    have hprododd : Odd (q * (U / q)) := by
      rw [hprod]
      exact hUodd
    have hUqodd : Odd (U / q) := Nat.Odd.of_mul_right hprododd
    rw [hMq]
    rw [Nat.ModEq]
    rcases hUqodd with ⟨k, hk⟩
    omega
  have hsum : Nat.ModEq 4 (∑ q ∈ M.primeFactors.erase 2, M / q)
      (2 * (M.primeFactors.erase 2).card) := by
    have h := Nat.ModEq.sum hterm
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h
  rw [← Finset.card_erase_of_mem h2mem]
  rw [← Finset.add_sum_erase M.primeFactors (fun q => M / q) h2mem]
  exact Nat.ModEq.add_left (M / 2) hsum
-- simp.AI include end: even_deriv_mod4

theorem odd_branch_even_deriv_mod4 (M N q1 q2 : ℕ) (hM : 2 ≤ M) (hMq : M = q1 + q2)
    (hNq : N = q1 * q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hsqM : Squarefree M)
    (hNM : (∑ r ∈ M.primeFactors, M / r) = N) :
    Nat.ModEq 4 N (M / 2 + 2 * (M.primeFactors.card - 1)) := by
  obtain ⟨a, ha⟩ := hodd1
  obtain ⟨b, hb⟩ := hodd2
  have hEven : Even M := by
    refine ⟨a + b + 1, ?_⟩
    omega
  have h := even_deriv_mod4 M hEven hsqM
  rwa [hNM] at h
-- simp.AI include end: odd_branch_even_deriv_mod4

theorem odd_branch_mod4_witness_residue (M N q1 q2 : ℕ) (hM : 2 ≤ M) (hMq : M = q1 + q2)
    (hNq : N = q1 * q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hsqM : Squarefree M)
    (hNM : (∑ r ∈ M.primeFactors, M / r) = N) :
    N % 4 = (M / 2 + 2 * (M.primeFactors.card - 1)) % 4 := by
  have h := odd_branch_even_deriv_mod4 M N q1 q2 hM hMq hNq hodd1 hodd2 hsqM hNM
  exact h
-- simp.AI include end: odd_branch_mod4_witness_residue

theorem two_element_odd_branch_card_parity_coupling_cycle (M N q1 q2 : ℕ) (hM : 2 ≤ M)
    (hMq : M = q1 + q2) (hNq : N = q1 * q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hp1 : Nat.Prime q1) (hp2 : Nat.Prime q2) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ r ∈ M.primeFactors, M / r) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcard : N.primeFactors.card = 2)
    (hoddN : ∀ q ∈ N.primeFactors, q ≠ 2) :
    (M.primeFactors.card % 2 = 1 ↔ M / 2 % 4 = 1) := by
  have hN2 : 2 ≤ N := by
    have h1 : 2 ≤ q1 := hp1.two_le
    have h2 : 2 ≤ q2 := hp2.two_le
    nlinarith [hNq]
  have hN8 := two_element_odd_branch_N_mod_eight M N hM hN2 hsqM hsqN hNM hcard hoddN
  have hw := odd_branch_mod4_witness_residue M N q1 q2 hM hMq hNq hodd1 hodd2 hsqM hMN
  have hN4 : N % 4 = 1 := by
    rcases hN8 with h | h <;> omega
  have hweq : (M / 2 + 2 * (M.primeFactors.card - 1)) % 4 = 1 := by
    rw [hN4] at hw
    exact hw.symm
  have hc1 : 1 ≤ M.primeFactors.card := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
  have hM4 : M % 4 = 2 := by
    have h1 : q1 % 2 = 1 := Nat.odd_iff.mp hodd1
    have h2 : q2 % 2 = 1 := Nat.odd_iff.mp hodd2
    have ha : q1 % 4 = 1 ∨ q1 % 4 = 3 := by omega
    have hb : q2 % 4 = 1 ∨ q2 % 4 = 3 := by omega
    have hN4' : (q1 * q2) % 4 = 1 := by rw [← hNq]; exact hN4
    rw [hMq]
    rcases ha with h | h <;> rcases hb with h' | h'
    · omega
    · rw [Nat.mul_mod, h, h'] at hN4'; norm_num at hN4'
    · rw [Nat.mul_mod, h, h'] at hN4'; norm_num at hN4'
    · omega
  omega
-- simp.AI include end: two_element_odd_branch_card_parity_coupling_cycle
theorem odd_branch_card_parity_M_mod_eight (M N q1 q2 : ℕ) (hM : 2 ≤ M) (hMq : M = q1 + q2)
    (hNq : N = q1 * q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hp1 : Nat.Prime q1) (hp2 : Nat.Prime q2) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ r ∈ M.primeFactors, M / r) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcard : N.primeFactors.card = 2)
    (hoddN : ∀ q ∈ N.primeFactors, q ≠ 2) :
    (M.primeFactors.card % 2 = 1 ↔ M % 8 = 2) := by
  have hc := two_element_odd_branch_card_parity_coupling_cycle M N q1 q2 hM hMq hNq hodd1 hodd2
    hp1 hp2 hsqM hsqN hMN hNM hcard hoddN
  have hN2 : 2 ≤ N := by
    have h1 : 2 ≤ q1 := hp1.two_le
    have h2 : 2 ≤ q2 := hp2.two_le
    nlinarith [hNq]
  have hN8 := two_element_odd_branch_N_mod_eight M N hM hN2 hsqM hsqN hNM hcard hoddN
  have hN4 : N % 4 = 1 := by rcases hN8 with h | h <;> omega
  have hM4 : M % 4 = 2 := by
    have h1 : q1 % 2 = 1 := Nat.odd_iff.mp hodd1
    have h2 : q2 % 2 = 1 := Nat.odd_iff.mp hodd2
    have ha : q1 % 4 = 1 ∨ q1 % 4 = 3 := by omega
    have hb : q2 % 4 = 1 ∨ q2 % 4 = 3 := by omega
    have hN4' : (q1 * q2) % 4 = 1 := by rw [← hNq]; exact hN4
    rw [hMq]
    rcases ha with h | h <;> rcases hb with h' | h'
    · omega
    · rw [Nat.mul_mod, h, h'] at hN4'; norm_num at hN4'
    · rw [Nat.mul_mod, h, h'] at hN4'; norm_num at hN4'
    · omega
  have key : M % 8 = 2 ↔ M / 2 % 4 = 1 := by
    obtain ⟨u, hu⟩ : ∃ u, M = 4 * u + 2 := by
      refine ⟨M / 4, ?_⟩
      have h1 := Nat.div_add_mod M 4
      omega
    have hM2 : M = 2 * (2 * u + 1) := by omega
    have hdiv : M / 2 = 2 * u + 1 := by
      rw [hM2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    have hgoal : (4 * u + 2) % 8 = 2 ↔ (2 * u + 1) % 4 = 1 := by
      have hpar : u % 2 = 0 ∨ u % 2 = 1 := by omega
      rcases hpar with h | h
      · obtain ⟨v, hv⟩ : ∃ v, u = 2 * v := by
          refine ⟨u / 2, ?_⟩
          have h3 := Nat.div_add_mod u 2
          omega
        rw [hv]
        omega
      · obtain ⟨v, hv⟩ : ∃ v, u = 2 * v + 1 := by
          refine ⟨u / 2, ?_⟩
          have h3 := Nat.div_add_mod u 2
          omega
        rw [hv]
        omega
    rw [hdiv, hu]
    exact hgoal
  exact hc.trans key.symm
