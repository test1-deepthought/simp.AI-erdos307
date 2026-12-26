import Mathlib

-- simp.AI include begin: cycle_41q42_sq_congruence sha256=37dd0c77ba45cef90ff6acf093f5bb10bebcb9bc849e4c7d2fdb080375d9662e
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

theorem cycle_41q42_sq_congruence (r q N : ℕ) (hr : r ∈ N.primeFactors) (hsq : Squarefree N)
    (hN : N = 41 * q + 42) (hNM : (∑ s ∈ N.primeFactors, N / s) = 42 * q) :
    (r : ℤ) ^ 2 ∣ ((42 * (r : ℤ) - 41) * (q : ℤ) - 42) := by
  have hres : (42 * q) % r = (N / r) % r :=
    cycle_congruence_mod_prime N (42 * q) r hsq hNM.symm hr
  have hmodeq : Nat.ModEq r (N / r) (42 * q) := hres.symm
  have hdvd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have hdvdZ : (r : ℤ) ∣ 42 * (q : ℤ) - ((N / r : ℕ) : ℤ) := by
    have hI : ((N / r : ℕ) : ℤ) ≡ (42 * (q : ℤ)) [ZMOD (r : ℤ)] := by
      exact_mod_cast hmodeq
    exact Int.ModEq.dvd hI
  have hmulN : (r : ℤ) * ((N / r : ℕ) : ℤ) = (N : ℤ) := by
    have h := Nat.mul_div_cancel' hdvd
    have h' := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at h'
    simpa using h'
  have hval : (r : ℤ) * (42 * (q : ℤ) - ((N / r : ℕ) : ℤ))
      = (42 * (r : ℤ) - 41) * (q : ℤ) - 42 := by
    have hNc : (N : ℤ) = 41 * (q : ℤ) + 42 := by exact_mod_cast hN
    rw [mul_sub, hmulN, hNc]
    ring
  have h2 : (r : ℤ) * (r : ℤ) ∣ (r : ℤ) * (42 * (q : ℤ) - ((N / r : ℕ) : ℤ)) :=
    mul_dvd_mul_left (r : ℤ) hdvdZ
  rw [hval] at h2
  rw [pow_two]
  exact h2
-- simp.AI include end: cycle_41q42_sq_congruence

theorem least_prime_41q42_bound (r q N : ℕ) (hq : Nat.Prime q) (hr : r ∈ N.primeFactors)
    (hsq : Squarefree N) (hN : N = 41 * q + 42)
    (hNM : (∑ s ∈ N.primeFactors, N / s) = 42 * q) :
    r ≤ 42 * q := by
  have hdiv := cycle_41q42_sq_congruence r q N hr hsq hN hNM
  have hr2 : 2 ≤ r := (Nat.mem_primeFactors.mp hr).1.two_le
  have hr2c : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
  have hq2c : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
  have hge : (43 : ℤ) ≤ 42 * (r : ℤ) - 41 := by linarith
  have hDpos : (0 : ℤ) < (42 * (r : ℤ) - 41) * (q : ℤ) - 42 := by nlinarith
  have hle : (r : ℤ) ^ 2 ≤ (42 * (r : ℤ) - 41) * (q : ℤ) - 42 :=
    Int.le_of_dvd hDpos hdiv
  have hlt : (r : ℤ) * (r : ℤ) < (r : ℤ) * (42 * (q : ℤ)) := by
    have : (r : ℤ) ^ 2 = (r : ℤ) * (r : ℤ) := pow_two _
    nlinarith
  have hlt2 : (r : ℤ) < 42 * (q : ℤ) := by
    by_contra hcon
    nlinarith [hlt, hr2c, hcon]
  have hfin : (r : ℤ) ≤ 42 * (q : ℤ) := le_of_lt hlt2
  exact_mod_cast hfin
