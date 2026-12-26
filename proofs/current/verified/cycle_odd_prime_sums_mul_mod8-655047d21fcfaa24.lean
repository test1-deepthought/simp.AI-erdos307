import Mathlib

open Nat

-- simp.AI include begin: odd_deriv_mod8 sha256=fa3d6fcf73b758903eb5c54b6ef5ce76eba12d32ea319bfd6ac5e147e1eefd06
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
-- simp.AI include end: odd_deriv_mod8

-- simp.AI include begin: coprime_eight_of_odd sha256=f0d4913d0dc33e0ac5fb3fa897b1b0e413f65803cd33e7870d126535f5c4e337
lemma coprime_eight_of_odd (m : ℕ) (hm : Odd m) : Nat.Coprime m 8 := by
  have h2 : Nat.Coprime m 2 := by
    rw [Nat.coprime_comm]
    exact Nat.coprime_two_left.mpr hm
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  rw [h8]
  exact Nat.Coprime.pow_right 3 h2
-- simp.AI include end: coprime_eight_of_odd
theorem cycle_odd_prime_sums_mul_mod8 (M N : ℕ) (hM : Odd M) (hN : Odd N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    Nat.ModEq 8 ((∑ p ∈ M.primeFactors, p) * (∑ q ∈ N.primeFactors, q)) 1 := by
  have key : ∀ a b : ℕ, a % 2 = 1 → Nat.ModEq 8 a (a * b) → b % 8 = 1 := by
    intro a b ha h
    have hm : a % 8 = (a * b) % 8 := h
    rw [Nat.mul_mod] at hm
    have hlt : a % 8 < 8 := Nat.mod_lt a (by norm_num)
    have hpar : (a % 8) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd a (by norm_num : (2 : ℕ) ∣ 8)]
      exact ha
    have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    have hb : b % 8 < 8 := Nat.mod_lt b (by norm_num)
    rcases ha8 with h8 | h8 | h8 | h8 <;> (rw [h8] at hm; omega)
  set s : ℕ := ∑ p ∈ M.primeFactors, p
  set t : ℕ := ∑ q ∈ N.primeFactors, q
  have hA : Nat.ModEq 8 N (M * s) := by
    have h := odd_deriv_mod8 M hM
    rw [hMN] at h
    simpa [s] using h
  have hB : Nat.ModEq 8 M (N * t) := by
    have h := odd_deriv_mod8 N hN
    rw [hNM] at h
    simpa [t] using h
  have hP : Nat.ModEq 8 (N * M) ((M * s) * (N * t)) := Nat.ModEq.mul hA hB
  have hcomm : Nat.ModEq 8 (M * N) (N * M) := by
    rw [Nat.mul_comm M N]
  have h2 : (M * s) * (N * t) = M * N * (s * t) := by ring
  have h' : Nat.ModEq 8 (M * N) (M * N * (s * t)) :=
    (hcomm.trans hP).trans (by rw [h2])
  have hMNodd : Odd (M * N) := hM.mul hN
  have hodd : (M * N) % 2 = 1 := Nat.odd_iff.mp hMNodd
  have hst : (s * t) % 8 = 1 := key (M * N) (s * t) hodd h'
  show (s * t) % 8 = 1 % 8
  omega
