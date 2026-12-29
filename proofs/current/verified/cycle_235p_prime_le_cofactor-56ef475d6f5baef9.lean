import Mathlib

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

theorem no_cycle_235p_least_prime_sq_rule (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) :
    r ^ 2 ∣ 31 * N + 900 * r :=
  cycle_235p_least_prime_sq_congruence p N r hp hp7 hsq hN hr hderiv

theorem cofactor_congruence_235p (p N q : ℕ) (hN : N = 31 * p + 30)
    (hsqN : Squarefree N) (hq : q ∈ N.primeFactors)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = 30 * p) :
    (q : ℤ) ∣ (30 * (p : ℤ) - ((N / q : ℕ) : ℤ)) := by
  have hmod : (30 * p) % q = (N / q) % q := by
    have h := sum_div_mod_prime_of_mem_primeFactors N q hsqN hq
    rwa [hNM] at h
  have hA : q * (30 * p / q) + (30 * p) % q = 30 * p := Nat.div_add_mod (30 * p) q
  have hB : q * ((N / q) / q) + (N / q) % q = N / q := Nat.div_add_mod (N / q) q
  have h1 : ((30 * p : ℕ) : ℤ)
      = (q : ℤ) * (((30 * p) / q : ℕ) : ℤ) + (((30 * p) % q : ℕ) : ℤ) := by
    have h0 := hA
    exact_mod_cast h0.symm
  have h2 : ((N / q : ℕ) : ℤ)
      = (q : ℤ) * (((N / q) / q : ℕ) : ℤ) + (((N / q) % q : ℕ) : ℤ) := by
    have h0 := hB
    exact_mod_cast h0.symm
  have hc : ((30 * p : ℕ) : ℤ) = 30 * (p : ℤ) := by push_cast; ring
  have hr : (((30 * p) % q : ℕ) : ℤ) = (((N / q) % q : ℕ) : ℤ) := by rw [hmod]
  refine ⟨(((30 * p) / q : ℕ) : ℤ) - (((N / q) / q : ℕ) : ℤ), ?_⟩
  have hd : (q : ℤ) * ((((30 * p) / q : ℕ) : ℤ) - (((N / q) / q : ℕ) : ℤ))
      = (q : ℤ) * (((30 * p) / q : ℕ) : ℤ) - (q : ℤ) * (((N / q) / q : ℕ) : ℤ) := by ring
  rw [hd]
  linarith [h1, h2, hc, hr]

theorem cofactor_235p_q_sq_dvd (p N q : ℕ) (hN : N = 31 * p + 30) (hsqN : Squarefree N) (hq : q ∈ N.primeFactors) (hNM : (∑ r ∈ N.primeFactors, N / r) = 30 * p) : (q : ℤ) ^ 2 ∣ 30 * (p : ℤ) * q - (N : ℤ) := by
  have hqD : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hcong : (q : ℤ) ∣ (30 * (p : ℤ) - ((N / q : ℕ) : ℤ)) :=
    cofactor_congruence_235p p N q hN hsqN hq hNM
  obtain ⟨m, hm⟩ := hcong
  have hqd : (q : ℤ) * ((N / q : ℕ) : ℤ) = (N : ℤ) := by
    have h0 : q * (N / q) = N := Nat.mul_div_cancel' hqD
    exact_mod_cast h0
  refine ⟨m, ?_⟩
  have h2 : (q : ℤ) * (30 * (p : ℤ) - ((N / q : ℕ) : ℤ)) = (q : ℤ)^2 * m := by
    rw [hm]; ring
  rw [← h2]
  rw [mul_sub, hqd]
  ring

theorem cycle_235p_prime_le_cofactor (p N q : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ r ∈ N.primeFactors, N / r) = 30 * p) (hq : q ∈ N.primeFactors) : q ≤ 31 * (N / q) + 900 := by
  have hqP : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
  have hqpos : 0 < q := hqP.pos
  have hqD : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hqd : q * (N / q) = N := Nat.mul_div_cancel' hqD
  obtain ⟨s, hs⟩ := no_cycle_235p_least_prime_sq_rule p N q hp hp7 hsq hN hderiv hq
  have h31 : 31 * N = q * (31 * (N / q)) := by
    conv_lhs => rw [hqd.symm]
    ring
  have h1 : q * (q * s) = 31 * N + 900 * q := by
    rw [hs, pow_two]; ring
  have h2 : 31 * N + 900 * q = q * (31 * (N / q) + 900) := by
    rw [h31]; ring
  have h3 : q * (q * s) = q * (31 * (N / q) + 900) := by rw [h1, h2]
  have hcancel : q * s = 31 * (N / q) + 900 :=
    mul_left_cancel₀ (Nat.pos_iff_ne_zero.mp hqpos) h3
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | hsp
    · exfalso
      subst h0
      simp at h1
      omega
    · exact hsp
  calc q = q * 1 := (mul_one q).symm
    _ ≤ q * s := Nat.mul_le_mul_left q hs1
    _ = 31 * (N / q) + 900 := hcancel