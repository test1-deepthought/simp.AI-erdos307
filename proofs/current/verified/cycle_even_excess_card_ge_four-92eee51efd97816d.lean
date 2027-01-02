-- simp.AI include begin: cycle_even_side_N_card_and_prime_sum_mod_four sha256=e42360adb9b1c09a8f987fa0c1f92801146c3c56d7f537be44ace9bd462c891e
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

-- simp.AI include begin: odd_squarefree_deriv_parity sha256=9d4c20d0099d424319fde3893add2b2d9486aa30808643e130ef50244a51e031
theorem odd_squarefree_deriv_parity (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M) :
    Odd (∑ p ∈ M.primeFactors, M / p) ↔ Odd M.primeFactors.card := by
  have hterm : ∀ p ∈ M.primeFactors, Odd (M / p) := by
    intro p hp
    have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hmul : p * (M / p) = M := Nat.mul_div_cancel' hdvd
    have hodd' : Odd (p * (M / p)) := by rw [hmul]; exact hodd
    exact (Nat.odd_mul.1 hodd').2
  have key : ∀ s : Finset ℕ, (∀ x ∈ s, Odd (M / x)) →
      (Odd (∑ x ∈ s, M / x) ↔ Odd s.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _
        simp
    | insert a s ha ih =>
        intro hall
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have ha1 : Odd (M / a) := hall a (Finset.mem_insert_self a s)
        have hrest : ∀ x ∈ s, Odd (M / x) := fun x hx => hall x (Finset.mem_insert_of_mem hx)
        have hS := ih hrest
        have hSm : ((∑ x ∈ s, M / x) % 2 = 1) ↔ (s.card % 2 = 1) := by
          have h1 := hS
          simp only [Nat.odd_iff] at h1
          exact h1
        have ha1m : (M / a) % 2 = 1 := Nat.odd_iff.1 ha1
        have hX : (∑ x ∈ s, M / x) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hY : s.card % 2 < 2 := Nat.mod_lt _ (by norm_num)
        rw [Nat.odd_iff, Nat.odd_iff, Nat.add_mod, Nat.add_mod, ha1m]
        omega
  exact key M.primeFactors hterm
-- simp.AI include end: odd_squarefree_deriv_parity

theorem cycle_even_side_N_card_and_prime_sum_mod_four (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqN : Squarefree N) (hoddN : Odd N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hevenM : Even M) (hM4 : M % 4 = 2) : Even N.primeFactors.card ∧ (∑ q ∈ N.primeFactors, q) % 4 = 2 := by
  constructor
  · have h := odd_squarefree_deriv_parity N hsqN hN hoddN
    rw [hNM] at h
    have hMnot : ¬ Odd M := by
      intro hodd
      rw [Nat.odd_iff] at hodd
      rw [Nat.even_iff] at hevenM
      omega
    have hcardnot : ¬ Odd N.primeFactors.card := fun hc => hMnot (h.mpr hc)
    exact Nat.not_odd_iff_even.mp hcardnot
  · have hmod : Nat.ModEq 4 M (N * ∑ q ∈ N.primeFactors, q) := by
      have h := odd_deriv_mod4 N hoddN
      rw [hNM] at h
      exact h
    have hmul : (N * ∑ q ∈ N.primeFactors, q) % 4 = 2 := by
      have hh : M % 4 = (N * ∑ q ∈ N.primeFactors, q) % 4 := hmod
      omega
    have hN2 : N % 2 = 1 := Nat.odd_iff.mp hoddN
    have hN4 : N % 4 = 1 ∨ N % 4 = 3 := Nat.odd_mod_four_iff.mp hN2
    have hmul2 : ((N % 4) * ((∑ q ∈ N.primeFactors, q) % 4)) % 4 = 2 := by
      rw [Nat.mul_mod] at hmul
      exact hmul
    rcases hN4 with h1 | h3
    · rw [h1] at hmul2
      rw [one_mul, Nat.mod_mod] at hmul2
      exact hmul2
    · rw [h3] at hmul2
      have hslt : (∑ q ∈ N.primeFactors, q) % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have hS4 : (∑ q ∈ N.primeFactors, q) % 4 = 0 ∨ (∑ q ∈ N.primeFactors, q) % 4 = 1 ∨ (∑ q ∈ N.primeFactors, q) % 4 = 2 ∨ (∑ q ∈ N.primeFactors, q) % 4 = 3 := by omega
      rcases hS4 with h0 | h1' | h2 | h3'
      · rw [h0] at hmul2; norm_num at hmul2
      · rw [h1'] at hmul2; norm_num at hmul2
      · rw [h2] at hmul2; exact h2
      · rw [h3'] at hmul2; norm_num at hmul2
-- simp.AI include end: cycle_even_side_N_card_and_prime_sum_mod_four

theorem cycle_even_excess_card_ge_four (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqN : Squarefree N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hevenM : Even M) (hM4 : M % 4 = 2)
    (hcardN : 3 ≤ N.primeFactors.card) :
    4 ≤ N.primeFactors.card := by
  have h2M : (2 : ℕ) ∣ M := even_iff_two_dvd.mp hevenM
  have hnot2N : ¬ (2 : ℕ) ∣ N := by
    intro h2d
    have hdvd : (2 : ℕ) ∣ Nat.gcd M N := Nat.dvd_gcd h2M h2d
    rw [show Nat.gcd M N = 1 from hcop] at hdvd
    omega
  have hoddN : Odd N := by
    rw [Nat.odd_iff]
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · exfalso
      exact hnot2N (Nat.dvd_of_mod_eq_zero h)
    · exact h
  obtain ⟨he, -⟩ :=
    cycle_even_side_N_card_and_prime_sum_mod_four M N hM hN hsqN hoddN hNM hevenM hM4
  rcases he with ⟨k, hk⟩
  omega
