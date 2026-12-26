import Mathlib

-- simp.AI include begin: cycle_sum_mod8_congruence sha256=41c6be69e5d2667174e886833bfb1d8bdc169ec48b7b2120ed1441a772db7a30
theorem odd_deriv_mod8 (N : ℕ) (hN : Odd N) :
    Nat.ModEq 8 (∑ q ∈ N.primeFactors, N / q) (N * ∑ q ∈ N.primeFactors, q) := by
  have hterm : ∀ q ∈ N.primeFactors, Nat.ModEq 8 (N / q) (N * q) := by
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hqOdd : Odd q := by
      have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
      exact (Nat.odd_mul.mp hoddmul).1
    have hq8 : q ^ 2 % 8 = 1 := by
      rcases hqOdd with ⟨k, hk⟩
      rw [hk]
      have hk2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      rw [hk2]
      rcases Nat.even_mul_succ_self k with ⟨t, ht⟩
      rw [ht]
      omega
    have hq8mod : Nat.ModEq 8 (q ^ 2) 1 := by
      show q ^ 2 % 8 = 1 % 8
      rw [hq8]
    have h1 : q ^ 2 * (N / q) = N * q := by
      calc
        q ^ 2 * (N / q) = (q * (N / q)) * q := by ring
        _ = N * q := by rw [hmul]
    have hstep : Nat.ModEq 8 (N / q) (q ^ 2 * (N / q)) := by
      have hm := Nat.ModEq.mul_right (N / q) hq8mod
      simpa using hm.symm
    simpa [h1] using hstep
  have hsum := Nat.ModEq.sum hterm
  have hfactor : (∑ q ∈ N.primeFactors, N * q) = N * ∑ q ∈ N.primeFactors, q := by
    rw [Finset.mul_sum]
  simpa [hfactor] using hsum

theorem cycle_sum_mod8_congruence (M N : ℕ) (hM : Odd M) (hN : Odd N)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q)
    (hNM : M = ∑ q ∈ N.primeFactors, N / q) :
    Nat.ModEq 8 (∑ p ∈ M.primeFactors, p) (∑ q ∈ N.primeFactors, q) := by
  let SM : ℕ := ∑ p ∈ M.primeFactors, p
  let SN : ℕ := ∑ q ∈ N.primeFactors, q
  change Nat.ModEq 8 SM SN
  have hsq8 : ∀ x : ℕ, Odd x → x ^ 2 % 8 = 1 := by
    intro x hx
    rcases hx with ⟨k, hk⟩
    rw [hk]
    have hk2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [hk2]
    rcases Nat.even_mul_succ_self k with ⟨t, ht⟩
    rw [ht]
    omega
  have hMder := odd_deriv_mod8 M hM
  change Nat.ModEq 8 (∑ p ∈ M.primeFactors, M / p) (M * SM) at hMder
  rw [← hMN] at hMder
  have hMmul := Nat.ModEq.mul_right M hMder
  have hMeq : (M * SM) * M = M ^ 2 * SM := by ring
  rw [hMeq] at hMmul
  have hM2 : Nat.ModEq 8 (M ^ 2) 1 := by
    show M ^ 2 % 8 = 1 % 8
    rw [hsq8 M hM]
  have hM2SM : Nat.ModEq 8 (M ^ 2 * SM) SM := by
    have h := Nat.ModEq.mul_right SM hM2
    simpa using h
  have hprod1 : Nat.ModEq 8 (N * M) SM := Nat.ModEq.trans hMmul hM2SM
  have hSMfin : Nat.ModEq 8 SM (M * N) := by
    have hcomm : N * M = M * N := Nat.mul_comm N M
    rw [hcomm] at hprod1
    exact hprod1.symm
  have hNder := odd_deriv_mod8 N hN
  change Nat.ModEq 8 (∑ q ∈ N.primeFactors, N / q) (N * SN) at hNder
  rw [← hNM] at hNder
  have hNmul := Nat.ModEq.mul_right N hNder
  have hNeq : (N * SN) * N = N ^ 2 * SN := by ring
  rw [hNeq] at hNmul
  have hN2 : Nat.ModEq 8 (N ^ 2) 1 := by
    show N ^ 2 % 8 = 1 % 8
    rw [hsq8 N hN]
  have hN2SN : Nat.ModEq 8 (N ^ 2 * SN) SN := by
    have h := Nat.ModEq.mul_right SN hN2
    simpa using h
  have hprod2 : Nat.ModEq 8 (M * N) SN := Nat.ModEq.trans hNmul hN2SN
  exact Nat.ModEq.trans hSMfin hprod2
-- simp.AI include end: cycle_sum_mod8_congruence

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

theorem odd_cycle_mod8_residue_trichotomy (M N : ℕ) (hM : Odd M) (hN : Odd N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∑ p ∈ M.primeFactors, p) % 8 = (∑ q ∈ N.primeFactors, q) % 8 ∨
      (∑ p ∈ M.primeFactors, p) % 8 * ((∑ q ∈ N.primeFactors, q) % 8) % 8 = 1 := by
  left
  have h := cycle_sum_mod8_congruence M N hM hN hMN.symm hNM.symm
  exact h
