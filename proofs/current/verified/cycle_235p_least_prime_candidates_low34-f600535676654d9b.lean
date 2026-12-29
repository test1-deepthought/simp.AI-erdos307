theorem cycle_235p_least_prime_candidates_low34 (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hr34 : r ≤ 34) : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrdvd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have hr2 : r ≠ 2 := by
    intro h
    subst h
    have hd : 2 ∣ 31 * p + 30 := by simpa [hN] using hrdvd
    have hmod : (31 * p + 30) % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hp2 : p % 2 = 0 := by omega
    have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero hp2
    have : p = 2 := (hp.dvd_iff_eq (by norm_num : (2 : ℕ) ≠ 1)).mp h2p
    omega
  have hr3 : r ≠ 3 := by
    intro h
    subst h
    have hd : 3 ∣ 31 * p + 30 := by simpa [hN] using hrdvd
    have hmod : (31 * p + 30) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hpm : p % 3 = 0 := by omega
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero hpm
    have : p = 3 := (hp.dvd_iff_eq (by norm_num : (3 : ℕ) ≠ 1)).mp h3p
    omega
  have hr5 : r ≠ 5 := by
    intro h
    subst h
    have hd : 5 ∣ 31 * p + 30 := by simpa [hN] using hrdvd
    have hmod : (31 * p + 30) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hpm : p % 5 = 0 := by omega
    have h5p : 5 ∣ p := Nat.dvd_of_mod_eq_zero hpm
    have : p = 5 := (hp.dvd_iff_eq (by norm_num : (5 : ℕ) ≠ 1)).mp h5p
    omega
  have hr31 : r ≠ 31 := by
    intro h
    subst h
    have hd : 31 ∣ 31 * p + 30 := by simpa [hN] using hrdvd
    have hmod : (31 * p + 30) % 31 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega
  have hrge2 : 2 ≤ r := hrprime.two_le
  interval_cases r <;> norm_num at hrprime
  all_goals simp_all
