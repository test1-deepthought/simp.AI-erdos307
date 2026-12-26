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
