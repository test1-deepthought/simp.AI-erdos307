import Mathlib

-- cycle_235p_count_mod_four: the partner side N = 31p+30 of the surviving card-4 excess family
-- satisfies omega(N) + 2 * #{q : q = 3 mod 4} = 2 (mod 4).

-- simp.AI include begin: odd_235p sha256=d10e66d1af074544065c930f33ca72d1e3b1b4d0ce73b8cc4f9d3b354d71ce00
def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

theorem odd_235p (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) : Odd (31 * p + 30) := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hpodd
  exact ⟨31 * k + 30, by omega⟩
-- simp.AI include end: odd_235p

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

-- simp.AI include begin: sum_mod_four_of_odd_finset sha256=57502750f421f03f2de8ad2b47b3165c22b61d92227d2df3d812a0dda6e91d44
theorem sum_mod_four_of_odd_finset (S : Finset ℕ) (hS : ∀ q ∈ S, q % 2 = 1) :
    (∑ q ∈ S, q) % 4 = (S.card + 2 * (S.filter (fun q => q % 4 = 3)).card) % 4 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha1 : a % 2 = 1 := hS a (Finset.mem_insert_self a s)
      have hs : ∀ q ∈ s, q % 2 = 1 := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have ihn := ih hs
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hcard : ((insert a s).filter (fun q => q % 4 = 3)).card
          = (if a % 4 = 3 then 1 else 0) + (s.filter (fun q => q % 4 = 3)).card := by
        rw [Finset.filter_insert]
        split_ifs with h3
        · rw [Finset.card_insert_of_notMem]
          · omega
          · simp [ha]
        · simp
      rw [hcard]
      have hd := Nat.div_add_mod a 4
      have hd2 := Nat.div_add_mod (∑ q ∈ s, q) 4
      by_cases h3 : a % 4 = 3
      · simp only [h3, if_true]
        omega
      · have ha4 : a % 4 = 1 := by omega
        simp only [h3, if_false]
        omega
-- simp.AI include end: sum_mod_four_of_odd_finset

theorem cycle_235p_count_mod_four (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    Nat.ModEq 4 (N.primeFactors.card + 2 * (N.primeFactors.filter (fun q => q % 4 = 3)).card) 2 := by
  have hOddN : Odd N := by
    rw [hN]
    exact odd_235p p hp hp7
  have hOddp : Odd p := hp.odd_of_ne_two (by omega)
  -- 30 * p is 2 modulo 4
  have h30 : (30 * p) % 4 = 2 := by
    obtain ⟨k, hk⟩ := hOddp
    rw [hk]
    omega
  -- the derivative of the odd squarefree N is congruent to N * (sum of prime factors)
  have hmod := odd_deriv_mod4 N hOddN
  rw [hderiv] at hmod
  have hNsum : Nat.ModEq 4 (N * ∑ q ∈ N.primeFactors, q) (30 * p) := hmod.symm
  have h2 : Nat.ModEq 4 (30 * p) 2 := by
    show (30 * p) % 4 = 2 % 4
    rw [h30]
  have hprod : (N * ∑ q ∈ N.primeFactors, q) % 4 = 2 := (hNsum.trans h2)
  -- remove the odd factor N modulo 4
  have hN4 : N % 4 = 1 ∨ N % 4 = 3 := by
    have h2' : N % 2 = 1 := Nat.odd_iff.mp hOddN
    have h3 : N % 4 % 2 = N % 2 := by
      rw [Nat.mod_mod_of_dvd N (by decide : 2 ∣ 4)]
    omega
  have hNsq : N * N % 4 = 1 := by
    rw [← sq]
    exact odd_sq_mod_four N hOddN
  have hA : (N * (N * ∑ q ∈ N.primeFactors, q)) % 4 = (∑ q ∈ N.primeFactors, q) % 4 := by
    rw [← Nat.mul_assoc, Nat.mul_mod, hNsq]
    omega
  have hB : (N * (N * ∑ q ∈ N.primeFactors, q)) % 4 = 2 := by
    rw [Nat.mul_mod, hprod]
    rcases hN4 with h | h <;> rw [h] <;> norm_num
  have hsum4 : (∑ q ∈ N.primeFactors, q) % 4 = 2 := by
    rw [← hA, hB]
  -- every prime factor of the odd N is odd
  have hoddpr : ∀ q ∈ N.primeFactors, q % 2 = 1 := by
    intro q hq
    have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hqne : q ≠ 2 := by
      intro hq2
      have hdvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
      rw [hq2] at hdvd
      have h0 : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have h1 : N % 2 = 1 := Nat.odd_iff.mp hOddN
      omega
    rcases hqprime.eq_two_or_odd with h2' | hodd
    · exact absurd h2' hqne
    · exact hodd
  have hfour := sum_mod_four_of_odd_finset N.primeFactors hoddpr
  show (N.primeFactors.card + 2 * (N.primeFactors.filter (fun q => q % 4 = 3)).card) % 4 = 2 % 4
  rw [← hfour, hsum4]
