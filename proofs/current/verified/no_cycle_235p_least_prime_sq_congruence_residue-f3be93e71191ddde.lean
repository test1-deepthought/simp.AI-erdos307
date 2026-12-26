import Mathlib

-- residue form

-- simp.AI include begin: cycle_235p_least_prime_sq_congruence sha256=4c1287e86ec10ee893237dbff6edb5f293fe1bc5a58c390d2b2d67639c9b82d8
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

theorem cycle_235p_least_prime_sq_congruence (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30) (hr : r ∈ N.primeFactors)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    r ^ 2 ∣ 31 * N + 900 * r := by
  have hmod : (30 * p) % r = (N / r) % r :=
    cycle_congruence_mod_prime N (30 * p) r hsq hNM.symm hr
  have hrd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have hkey : r ∣ 31 * (N / r) + 900 := by
    have h1 : (N / r) ≡ 30 * p [MOD r] := by
      rw [Nat.ModEq]; exact hmod.symm
    have h2 : 31 * (N / r) ≡ 31 * (30 * p) [MOD r] :=
      (Nat.ModEq.refl 31).mul h1
    have h4 : 31 * (N / r) + 900 ≡ 31 * (30 * p) + 900 [MOD r] :=
      h2.add (Nat.ModEq.refl 900)
    have h5 : 31 * (30 * p) + 900 = 30 * N := by omega
    have h6 : r ∣ 30 * N := dvd_mul_of_dvd_right hrd 30
    have h7 : 31 * (30 * p) + 900 ≡ 0 [MOD r] := by
      rw [h5]
      show (30 * N) % r = 0 % r
      rw [Nat.mod_eq_zero_of_dvd h6]
      simp
    have h8 : 31 * (N / r) + 900 ≡ 0 [MOD r] := h4.trans h7
    rw [Nat.ModEq] at h8
    exact Nat.dvd_of_mod_eq_zero (by simpa using h8)
  have hmul : r * (31 * (N / r) + 900) = 31 * N + 900 * r := by
    have hNr : r * (N / r) = N := by
      rw [mul_comm]; exact Nat.div_mul_cancel hrd
    calc r * (31 * (N / r) + 900)
        = 31 * (r * (N / r)) + 900 * r := by ring
      _ = 31 * N + 900 * r := by rw [hNr]
  rw [pow_two, ← hmul]
  exact mul_dvd_mul_left r hkey
-- simp.AI include end: cycle_235p_least_prime_sq_congruence
theorem no_cycle_235p_least_prime_sq_congruence_residue (p N r : ℕ) (hp : Nat.Prime p)
    (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hcard : N.primeFactors.card = 16) (hr34 : r ≤ 34) :
    (31 * (N / r) + 900) % r = 0 ∧ (31 * (31 * p + 30) + 900 * r) % (r * r) = 0 := by
  have hsqc : r ^ 2 ∣ 31 * N + 900 * r :=
    cycle_235p_least_prime_sq_congruence p N r hp hp7 hsq hN hr hderiv
  have hrd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  have hNr : r * (N / r) = N := by
    rw [mul_comm]; exact Nat.div_mul_cancel hrd
  obtain ⟨k, hk⟩ := hsqc
  have hmul : r * (31 * (N / r) + 900) = 31 * N + 900 * r := by
    calc r * (31 * (N / r) + 900)
        = 31 * (r * (N / r)) + 900 * r := by ring
      _ = 31 * N + 900 * r := by rw [hNr]
  have heq : r * (31 * (N / r) + 900) = r * (r * k) := by
    rw [hmul, hk]; ring
  have hkey : 31 * (N / r) + 900 = r * k := Nat.mul_left_cancel hrpos heq
  refine ⟨Nat.mod_eq_zero_of_dvd ⟨k, hkey⟩, ?_⟩
  have hsub : 31 * (31 * p + 30) + 900 * r = 31 * N + 900 * r := by rw [hN]
  rw [hsub]
  exact Nat.mod_eq_zero_of_dvd (by
    simpa [pow_two] using cycle_235p_least_prime_sq_congruence p N r hp hp7 hsq hN hr hderiv)
