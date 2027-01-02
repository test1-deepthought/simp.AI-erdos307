-- t_one_cofactor_card_mod_four: cofactor weight congruence for derivSF m = 2m - 1

-- simp.AI include begin: sum_primes_mod_four_of_deriv_two_mul_sub_four sha256=5b3be31a7593c215e0bff7743fd112fcc2a67f81adb1a05759dc47d5b5d4d657
-- assembly

-- simp.AI include begin: odd_deriv_mod4 sha256=991bad0f0c076a31814453e6d2bae29acbcbbd313d0f317b10730938755ab4d1
theorem odd_deriv_mod4 (N : ℕ) (hN : Odd N) :
    Nat.ModEq 4 (∑ q ∈ N.primeFactors, N / q) (N * ∑ q ∈ N.primeFactors, q) := by
  have hterm : ∀ q ∈ N.primeFactors, Nat.ModEq 4 (N / q) (N * q) := by
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hqOdd : Odd q := by
      have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
      exact (Nat.odd_mul.mp hoddmul).1
    have hq2 : q ^ 2 % 4 = 1 := by
      rcases hqOdd with ⟨k, hk⟩
      rw [hk]
      have hk2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      rw [hk2]
      omega
    have hq2mod : Nat.ModEq 4 (q ^ 2) 1 := by
      show q ^ 2 % 4 = 1 % 4
      rw [hq2]
    have h1 : q ^ 2 * (N / q) = N * q := by
      calc
        q ^ 2 * (N / q) = (q * (N / q)) * q := by ring
        _ = N * q := by rw [hmul]
    have hstep : Nat.ModEq 4 (N / q) (q ^ 2 * (N / q)) := by
      have hm := Nat.ModEq.mul_right (N / q) hq2mod
      simpa using hm.symm
    simpa [h1] using hstep
  have hsum := Nat.ModEq.sum hterm
  have hfactor : (∑ q ∈ N.primeFactors, N * q) = N * ∑ q ∈ N.primeFactors, q := by
    rw [Finset.mul_sum]
  simpa [hfactor] using hsum

-- simp.AI include begin: odd_sq_mod_four sha256=3df2125b9c7fb8842f5fa4f6a9608939d32e1b8b1ca73c570d7c40c9ceffd02c
theorem odd_sq_mod_four (q : ℕ) (hq : Odd q) : q ^ 2 % 4 = 1 := by
  rcases hq with ⟨k, hk⟩
  rw [hk]
  have hk2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [hk2]
  omega
-- simp.AI include end: odd_sq_mod_four
-- simp.AI include end: odd_deriv_mod4
theorem sum_primes_mod_four_of_deriv_two_mul_sub_four (M : ℕ) (hodd : Odd M)
    (hM : 2 ≤ M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    Nat.ModEq 4 (∑ q ∈ M.primeFactors, q) 2 := by
  set S := ∑ q ∈ M.primeFactors, q
  have hm : Nat.ModEq 4 (2 * M - 4) (M * S) := by
    have h0 := odd_deriv_mod4 M hodd
    rwa [← h]
  have h1 : Nat.ModEq 4 (2 * M - 4) 2 := by
    obtain ⟨k, hk⟩ := hodd
    have heq : 2 * M - 4 = 4 * (k - 1) + 2 := by omega
    rw [heq, Nat.ModEq]
    omega
  have key : Nat.ModEq 4 (M * S) 2 := hm.symm.trans h1
  have hsq : Nat.ModEq 4 (M * M) 1 := by
    have h2 : M ^ 2 % 4 = 1 := odd_sq_mod_four M hodd
    have hsq2 : M * M = M ^ 2 := by ring
    show (M * M) % 4 = 1 % 4
    rw [hsq2, h2]
  have hmm : Nat.ModEq 4 ((M * M) * S) (1 * S) := hsq.mul (Nat.ModEq.refl S)
  have hmm' : Nat.ModEq 4 ((M * M) * S) S := by simpa using hmm
  have hmul : Nat.ModEq 4 (M * (M * S)) (M * 2) := (Nat.ModEq.refl M).mul key
  have hmul' : Nat.ModEq 4 ((M * M) * S) (M * 2) := by
    rw [show M * (M * S) = (M * M) * S by ring] at hmul
    exact hmul
  have hS : Nat.ModEq 4 S (M * 2) := hmm'.symm.trans hmul'
  have hM2 : Nat.ModEq 4 (M * 2) 2 := by
    obtain ⟨k, hk⟩ := hodd
    have heq : M * 2 = 4 * k + 2 := by omega
    rw [heq, Nat.ModEq]
    omega
  exact hS.trans hM2
-- simp.AI include end: sum_primes_mod_four_of_deriv_two_mul_sub_four

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree

theorem sum_ite_three_mod (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ q ∈ s, (if p q then (3 : ℕ) else 1)) = s.card + 2 * (s.filter p).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases h : p a
    · rw [if_pos h]
      have hfilt : (insert a s).filter p = insert a (s.filter p) := by
        rw [Finset.filter_insert, if_pos h]
      have hne : a ∉ s.filter p := fun hm => ha (Finset.mem_of_mem_filter a hm)
      rw [Finset.card_insert_of_notMem ha, hfilt, Finset.card_insert_of_notMem hne, ih]
      ring
    · rw [if_neg h]
      have hfilt : (insert a s).filter p = s.filter p := by
        rw [Finset.filter_insert, if_neg h]
      rw [Finset.card_insert_of_notMem ha, hfilt, ih]
      ring

theorem prod_ite_three_mod (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∏ q ∈ s, (if p q then (3 : ℕ) else 1)) = 3 ^ (s.filter p).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    by_cases h : p a
    · rw [if_pos h]
      have hfilt : (insert a s).filter p = insert a (s.filter p) := by
        rw [Finset.filter_insert, if_pos h]
      have hne : a ∉ s.filter p := fun hm => ha (Finset.mem_of_mem_filter a hm)
      rw [hfilt, Finset.card_insert_of_notMem hne, pow_succ, ih]
      ring
    · rw [if_neg h]
      have hfilt : (insert a s).filter p = s.filter p := by
        rw [Finset.filter_insert, if_neg h]
      rw [hfilt, ih]
      simp

theorem pow_three_even (i : ℕ) : (3 : ℕ) ^ (2 * i) % 4 = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : 2 * (i + 1) = 2 * i + 2 := by ring
    rw [h, pow_add, Nat.mul_mod, ih]
    simp

theorem pow_three_odd (i : ℕ) : (3 : ℕ) ^ (2 * i + 1) % 4 = 3 := by
  rw [pow_succ, Nat.mul_mod, pow_three_even i]

theorem t_one_cofactor_card_mod_four (m : ℕ) (hsq : Squarefree m) (hodd : Odd m) (hM : 2 ≤ m)
    (h : (∑ q ∈ m.primeFactors, m / q) = 2 * m - 1) :
    m.primeFactors.card % 4 = 1 := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = (m.primeFactors.filter (fun q => q % 4 = 3)).card := ⟨_, rfl⟩
  have hder := odd_deriv_mod4 m hodd
  have h21 : Nat.ModEq 4 (2 * m - 1) 1 := by
    obtain ⟨r, hr⟩ := hodd
    have heq : 2 * m - 1 = 4 * r + 1 := by omega
    rw [heq, Nat.ModEq]
    omega
  have hmS : Nat.ModEq 4 (m * ∑ q ∈ m.primeFactors, q) 1 := by
    have h1 : Nat.ModEq 4 (∑ q ∈ m.primeFactors, m / q) (2 * m - 1) := by rw [h]
    exact (hder.symm.trans h1).trans h21
  have hsqm : Nat.ModEq 4 (m * m) 1 := by
    have h2 : m ^ 2 % 4 = 1 := odd_sq_mod_four m hodd
    have hmul2 : m * m = m ^ 2 := by ring
    show (m * m) % 4 = 1 % 4
    rw [hmul2, h2]
  have hmm : Nat.ModEq 4 ((m * m) * (∑ q ∈ m.primeFactors, q))
      (∑ q ∈ m.primeFactors, q) := by
    have h1 : Nat.ModEq 4 ((m * m) * (∑ q ∈ m.primeFactors, q))
        (1 * (∑ q ∈ m.primeFactors, q)) :=
      hsqm.mul (Nat.ModEq.refl (∑ q ∈ m.primeFactors, q))
    simpa using h1
  have hmul : Nat.ModEq 4 (m * (m * (∑ q ∈ m.primeFactors, q))) (m * 1) :=
    (Nat.ModEq.refl m).mul hmS
  have hmul' : Nat.ModEq 4 ((m * m) * (∑ q ∈ m.primeFactors, q)) m := by
    rw [show m * (m * (∑ q ∈ m.primeFactors, q))
        = (m * m) * (∑ q ∈ m.primeFactors, q) by ring] at hmul
    simpa using hmul
  have hS : Nat.ModEq 4 (∑ q ∈ m.primeFactors, q) m := hmm.symm.trans hmul'
  have hq4 : ∀ q ∈ m.primeFactors, q % 4 = 1 ∨ q % 4 = 3 := by
    intro q hq
    have hqdvd : q ∣ m := (Nat.mem_primeFactors.mp hq).2.1
    have hmulq : q * (m / q) = m := Nat.mul_div_cancel' hqdvd
    have hqo : Odd q := by
      have h1 : Odd (q * (m / q)) := by rw [hmulq]; exact hodd
      exact (Nat.odd_mul.mp h1).1
    obtain ⟨r, hr⟩ := hqo
    rw [hr]
    omega
  have hind : ∀ q ∈ m.primeFactors,
      Nat.ModEq 4 q (if q % 4 = 3 then (3 : ℕ) else 1) := by
    intro q hq
    rcases hq4 q hq with h1 | h3
    · have hne : q % 4 ≠ 3 := by omega
      rw [if_neg hne]
      show q % 4 = 1 % 4
      rw [h1]
    · rw [if_pos h3]
      show q % 4 = 3 % 4
      rw [h3]
  have hsum_ind : Nat.ModEq 4 (∑ q ∈ m.primeFactors, q)
      (∑ q ∈ m.primeFactors, (if q % 4 = 3 then (3 : ℕ) else 1)) :=
    Nat.ModEq.sum hind
  have hsum_val : (∑ q ∈ m.primeFactors, (if q % 4 = 3 then (3 : ℕ) else 1))
      = m.primeFactors.card + 2 * t := by
    rw [ht]
    exact sum_ite_three_mod m.primeFactors (fun q => q % 4 = 3)
  have hprod_ind : Nat.ModEq 4 (∏ q ∈ m.primeFactors, q)
      (∏ q ∈ m.primeFactors, (if q % 4 = 3 then (3 : ℕ) else 1)) :=
    Nat.ModEq.prod hind
  have hprod_val : (∏ q ∈ m.primeFactors, (if q % 4 = 3 then (3 : ℕ) else 1))
      = 3 ^ t := by
    rw [ht]
    exact prod_ite_three_mod m.primeFactors (fun q => q % 4 = 3)
  have hm3 : Nat.ModEq 4 m (3 ^ t) := by
    have hp : m = ∏ q ∈ m.primeFactors, q := prod_primeFactors_squarefree m hsq
    rw [hp, ← hprod_val]
    exact hprod_ind
  have hkt : Nat.ModEq 4 (m.primeFactors.card + 2 * t) (3 ^ t) := by
    have hS_val : Nat.ModEq 4 (∑ q ∈ m.primeFactors, q)
        (m.primeFactors.card + 2 * t) := by
      rw [← hsum_val]
      exact hsum_ind
    exact (hS_val.symm.trans hS).trans hm3
  by_cases he : t % 2 = 0
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, t = 2 * i := ⟨t / 2, by omega⟩
    rw [hi] at hkt
    have h3 : 3 ^ (2 * i) % 4 = 1 := pow_three_even i
    have h4 : (m.primeFactors.card + 2 * (2 * i)) % 4 = 3 ^ (2 * i) % 4 := hkt
    rw [h3] at h4
    omega
  · have h3 : 3 ^ t % 4 = 3 := by
      have ht2 : t = 2 * (t / 2) + 1 := by omega
      rw [ht2]
      exact pow_three_odd (t / 2)
    have h4 : (m.primeFactors.card + 2 * t) % 4 = 3 ^ t % 4 := hkt
    rw [h3] at h4
    have h2t : 2 * t % 4 = 2 := by omega
    omega
