import Mathlib

-- simp.AI include begin: two_element_side_least_prime_dvd sha256=ca68cb6cefb8855a18f61810df7cf440af4d051b00bf3047a10ed0e436b0c5c8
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
theorem two_element_side_least_prime_dvd (M N q1 q2 r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hq1q2 : q1 ≠ q2) (hNfac : N = q1 * q2) (hMfac : M = q1 + q2)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ p ∈ M.primeFactors, r ≤ p) : r ∣ N - M / r := by
  have hcong : N % r = (M / r) % r := cycle_congruence_mod_prime M N r hsqM hMN.symm hr
  have hle : M / r ≤ N := by
    rw [← hMN]
    exact Finset.single_le_sum (f := fun p => M / p) (fun p _ => Nat.zero_le _) hr
  have hmod : N ≡ M / r [MOD r] := hcong
  exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
-- simp.AI include end: two_element_side_least_prime_dvd

-- simp.AI include begin: two_element_side_least_prime_sq_le sha256=5b59137e6ab1984f6ee55ebdf45ca92e99d0cf127f36a5693f54a2a3265aec6a
theorem two_element_side_least_prime_sq_le (M N q1 q2 r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hq1q2 : q1 ≠ q2) (hNfac : N = q1 * q2) (hMfac : M = q1 + q2)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ p ∈ M.primeFactors, r ≤ p) : r * r ≤ N := by
  have hrp : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hprod : ∏ p ∈ M.primeFactors, p = M := Nat.prod_primeFactors_of_squarefree hsqM
  have hmul : r * ∏ p ∈ M.primeFactors.erase r, p = M := by
    have h1 := Finset.mul_prod_erase M.primeFactors (fun p : ℕ => p) hr
    rw [hprod] at h1
    exact h1
  have hMleN : M ≤ N := by
    rw [hMfac, hNfac]
    have h1 := hq1.two_le
    have h2 := hq2.two_le
    rcases lt_or_gt_of_ne hq1q2 with hlt | hgt
    · have h3 : 3 ≤ q2 := by omega
      nlinarith
    · have h3 : 3 ≤ q1 := by omega
      nlinarith
  have hnonempty : (M.primeFactors.erase r).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hP1 : ∏ p ∈ M.primeFactors.erase r, p = 1 := by simp [hne]
    have hMr : M = r := by rw [← hmul, hP1, mul_one]
    have hpf : M.primeFactors = {r} := by
      ext p
      simp only [Finset.mem_singleton]
      constructor
      · intro hp
        have hpdv : p ∣ r := by
          rw [← hMr]
          exact Nat.dvd_of_mem_primeFactors hp
        have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
        rcases (Nat.dvd_prime hrp).mp hpdv with h1 | h2
        · exact absurd h1 hpp.ne_one
        · exact h2
      · intro hp
        rw [hp]
        exact hr
    have hsum : (∑ p ∈ M.primeFactors, M / p) = 1 := by
      rw [hpf, Finset.sum_singleton, hMr, Nat.div_self hrp.pos]
    omega
  obtain ⟨p0, hp0⟩ := hnonempty
  have hp0M : p0 ∈ M.primeFactors := Finset.mem_of_mem_erase hp0
  have hle : r ≤ p0 := hrmin p0 hp0M
  have hle1 : ∀ p ∈ M.primeFactors.erase r, 1 ≤ p := fun p hp =>
    le_of_lt (Nat.Prime.one_lt
      (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)).1)
  have hPge : p0 ≤ ∏ p ∈ M.primeFactors.erase r, p :=
    Finset.single_le_prod hle1 hp0
  have hMge : r * r ≤ M := by
    rw [← hmul]
    exact Nat.mul_le_mul_left r (le_trans hle hPge)
  exact le_trans hMge hMleN
-- simp.AI include end: two_element_side_least_prime_sq_le

theorem two_element_side_least_prime_sandwich (M N q1 q2 r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq1q2 : q1 ≠ q2)
    (hNfac : N = q1 * q2) (hMfac : M = q1 + q2)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ p ∈ M.primeFactors, r ≤ p) :
    r ∣ N - M / r ∧ r * r ≤ N := by
  have hdvd : r ∣ N - M / r :=
    two_element_side_least_prime_dvd M N q1 q2 r hM hN hcop hsqM hsqN hMN hNM hq1 hq2 hq1q2 hNfac hMfac hr hrmin
  have hsq : r * r ≤ N :=
    two_element_side_least_prime_sq_le M N q1 q2 r hM hN hcop hsqM hsqN hMN hNM hq1 hq2 hq1q2 hNfac hMfac hr hrmin
  exact ⟨hdvd, hsq⟩
