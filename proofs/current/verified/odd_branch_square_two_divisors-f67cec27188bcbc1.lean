import Mathlib

-- simp.AI include begin: derivative_ne_self_of_squarefree sha256=ed10dd3c31c5d758bdc549bd028b5214748ffa009d6b923899df936606133bf5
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

theorem derivative_ne_self_of_squarefree (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) :
    (∑ p ∈ M.primeFactors, M / p) ≠ M := by
  intro h
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < M)
  obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
  have hmod := sum_div_mod_prime_of_mem_primeFactors M p hsq hp
  rw [h, Nat.mod_eq_zero_of_dvd hdvd] at hmod
  have hdvd2 : p ∣ M / p := Nat.dvd_of_mod_eq_zero hmod.symm
  obtain ⟨t, ht⟩ := hdvd2
  have hMeq : p * (M / p) = M := Nat.mul_div_cancel' hdvd
  have hsquare : p * p ∣ M := ⟨t, by rw [← hMeq, ht]; ring⟩
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq) p hprime hsquare
-- simp.AI include end: derivative_ne_self_of_squarefree

theorem odd_branch_square_two_divisors (M q1 q2 p q : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hMsq : Squarefree M) (hM : M = q1 + q2)
    (hNM : (∑ r ∈ M.primeFactors, M / r) = q1 * q2)
    (hcard : M.primeFactors.card = 2) (hp : p ∈ M.primeFactors) (hq : q ∈ M.primeFactors)
    (hpq : p ≠ q) (hprime : ∀ r ∈ M.primeFactors, r = p ∨ r = q) (hqctx : q = q1 ∨ q = q2)
    (hMeq : ∀ r ∈ M.primeFactors, r = q1 ∨ r = q2) (hcardq : (M.primeFactors.erase q).card = 1)
    (hMprod : M = p * q) (hDiv : ∀ r ∈ M.primeFactors, r ∣ q1 * q2)
    (hMdiv : M ∣ q1 * q2) (hq1q2 : q1 * q2 = M) (hSmall : q1 * q2 ≤ M) : False := by
  have hq1ge : 2 ≤ q1 := hq1.two_le
  have hq2ge : 2 ≤ q2 := hq2.two_le
  have hM2 : 2 ≤ M := by
    rw [← hq1q2]
    nlinarith
  exact derivative_ne_self_of_squarefree M hM2 hMsq (by rw [hNM, hq1q2])
