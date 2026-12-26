import Mathlib

-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
theorem sum_div_mod_prime_of_mem_primeFactors (M p : ℕ) (hM : Squarefree M)
    (hp : p ∈ M.primeFactors) :
    (∑ q ∈ M.primeFactors, M / q) % p = (M / p) % p := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add M.primeFactors (fun q => M / q) hp
  have hdvd : p ∣ ∑ q ∈ M.primeFactors.erase p, M / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (M / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hp_prime.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  have hsum_eq : (∑ q ∈ M.primeFactors, M / q) = M / p + p * k := by
    rw [← hsplit, hk, add_comm]
  rw [hsum_eq]
  exact Nat.add_mul_mod_self_left (M / p) p k

theorem cycle_congruence_mod_prime (M N p : ℕ) (hM : Squarefree M)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q) (hp : p ∈ M.primeFactors) :
    N % p = (M / p) % p := by
  rw [hMN]
  exact sum_div_mod_prime_of_mem_primeFactors M p hM hp
-- simp.AI include end: cycle_congruence_mod_prime

-- simp.AI include begin: cycle_odd_prime_sums_congruent_mod8 sha256=2e9636ba7b79d92a47ed28ed64ba63f815f4b0ca6a5c477d97db0cdb7a00f533
-- simp.AI include begin: mod8_odd_mul_eq_one_congruent sha256=234aa7001d4d8bbc4870dc4c0e234b58d2cf3cc86c9784b5681fdc5648d27e66
theorem mod8_odd_mul_eq_one_congruent (A B : ℕ) (h : Nat.ModEq 8 (A * B) 1)
    (ha : Odd A) (hb : Odd B) : Nat.ModEq 8 A B := by
  have h1 : (A * B) % 8 = 1 := by
    have h' : (A * B) % 8 = 1 % 8 := h
    simpa using h'
  have h2 : ((A % 8) * (B % 8)) % 8 = 1 := by
    rw [Nat.mul_mod] at h1; exact h1
  have hA : A % 2 = 1 := Nat.odd_iff.mp ha
  have hB : B % 2 = 1 := Nat.odd_iff.mp hb
  have hA8 : A % 8 = 1 ∨ A % 8 = 3 ∨ A % 8 = 5 ∨ A % 8 = 7 := by omega
  have hB8 : B % 8 = 1 ∨ B % 8 = 3 ∨ B % 8 = 5 ∨ B % 8 = 7 := by omega
  change A % 8 = B % 8
  rcases hA8 with hA' | hA' | hA' | hA' <;>
    rcases hB8 with hB' | hB' | hB' | hB' <;>
    (simp only [hA', hB'] at h2 ⊢ <;> omega)
-- simp.AI include end: mod8_odd_mul_eq_one_congruent

-- simp.AI include begin: cycle_odd_prime_sums_mul_mod8 sha256=655047d21fcfaa245f661e658ac94fa0fab38dc59fcb5e56263429e44a987b81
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
-- simp.AI include end: cycle_odd_prime_sums_mul_mod8

-- simp.AI include begin: cycle_odd_factor_counts sha256=f979ace261d3a5a2758b3c99d62ee274155c26e857dc359b447a9b0d06f9a4cb
theorem odd_sum_div_odd_iff_card (N : ℕ) (hN : Odd N) :
    Odd (∑ q ∈ N.primeFactors, N / q) ↔ Odd N.primeFactors.card := by
  have hfilter : N.primeFactors.filter (fun q => Odd (N / q)) = N.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
    exact (Nat.odd_mul.mp hoddmul).2
  have h := Finset.odd_sum_iff_odd_card_odd (s := N.primeFactors) (f := fun q => N / q)
  simpa [hfilter] using h

theorem cycle_odd_factor_counts (M N : ℕ) (hM : Odd M) (hN : Odd N)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q)
    (hNM : M = ∑ q ∈ N.primeFactors, N / q) :
    Odd M.primeFactors.card ∧ Odd N.primeFactors.card := by
  constructor
  · apply (odd_sum_div_odd_iff_card M hM).mp
    rw [← hMN]
    exact hN
  · apply (odd_sum_div_odd_iff_card N hN).mp
    rw [← hNM]
    exact hM
-- simp.AI include end: cycle_odd_factor_counts

-- simp.AI include begin: odd_prime_sum_mod_two sha256=c366e3ad2b16b62c9bf285a8a228d70b1deac28935cee4a54c7bfcadebe6749b
theorem odd_prime_sum_mod_two (N : ℕ) (hN : Odd N) :
    (∑ q ∈ N.primeFactors, q) % 2 = N.primeFactors.card % 2 := by
  have h : ∀ q ∈ N.primeFactors, q % 2 = 1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hqne : q ≠ 2 := by
      intro h2
      rw [h2] at hqdvd
      exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr hqdvd)
    exact Nat.odd_iff.mp (hqp.odd_of_ne_two hqne)
  have key : ∀ s : Finset ℕ, (∀ q ∈ s, q % 2 = 1) → (∑ q ∈ s, q) % 2 = s.card % 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro hs
      have ha1 : a % 2 = 1 := hs a (Finset.mem_insert_self a t)
      have ht : ∀ q ∈ t, q % 2 = 1 := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hih : (∑ q ∈ t, q) % 2 = t.card % 2 := ih ht
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      omega
  exact key N.primeFactors h
-- simp.AI include end: odd_prime_sum_mod_two

theorem cycle_odd_prime_sums_congruent_mod8 (M N : ℕ) (hM : Odd M) (hN : Odd N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    Nat.ModEq 8 (∑ p ∈ M.primeFactors, p) (∑ q ∈ N.primeFactors, q) := by
  have hAB := cycle_odd_prime_sums_mul_mod8 M N hM hN hsqM hsqN hMN hNM
  have hcard := cycle_odd_factor_counts M N hM hN hMN.symm hNM.symm
  have hAodd : Odd (∑ p ∈ M.primeFactors, p) := by
    rw [Nat.odd_iff, odd_prime_sum_mod_two M hM]
    exact Nat.odd_iff.mp hcard.1
  have hBodd : Odd (∑ q ∈ N.primeFactors, q) := by
    rw [Nat.odd_iff, odd_prime_sum_mod_two N hN]
    exact Nat.odd_iff.mp hcard.2
  exact mod8_odd_mul_eq_one_congruent _ _ hAB hAodd hBodd
-- simp.AI include end: cycle_odd_prime_sums_congruent_mod8

theorem cycle_odd_least_prime_residue_congruence (M N r s : ℕ) (hM2 : 2 ≤ M) (hN2 : 2 ≤ N)
    (hM : Odd M) (hN : Odd N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hr : r ∈ M.primeFactors) (hs : s ∈ N.primeFactors)
    (hrmin : ∀ p ∈ M.primeFactors, r ≤ p) (hsmin : ∀ q ∈ N.primeFactors, s ≤ q) :
    Nat.ModEq r (M / r) N ∧ Nat.ModEq s (N / s) M ∧
      Nat.ModEq 8 (∑ p ∈ M.primeFactors, p) (∑ q ∈ N.primeFactors, q) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (cycle_congruence_mod_prime M N r hsqM hMN.symm hr).symm
  · exact (cycle_congruence_mod_prime N M s hsqN hNM.symm hs).symm
  · exact cycle_odd_prime_sums_congruent_mod8 M N hM hN hsqM hsqN hMN hNM
