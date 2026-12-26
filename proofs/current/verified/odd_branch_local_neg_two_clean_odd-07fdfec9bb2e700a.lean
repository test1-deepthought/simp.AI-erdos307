import Mathlib

-- simp.AI include begin: odd_branch_local_congruence_two_clean sha256=82f5fa2bc29c03cd76895633b8ecf77f4439f2a4b333c43cd3a6e4a684c0d5f2
/-! ## The coefficient-2 local congruence in the odd two-element branch (repaired) -/

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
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
-- simp.AI include end: sum_div_mod_prime_of_mem_primeFactors
theorem odd_branch_local_congruence_two_clean (m q1 q2 p : ℕ) (hm : 2 ≤ m)
    (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hp : p ∈ m.primeFactors) (hp2 : p ≠ 2) : p ∣ q2 ^ 2 + 2 * (m / p) := by
  have hpm : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
  -- q1 + q2 = 2m is divisible by p
  have hsum0 : q1 + q2 ≡ 0 [MOD p] := by
    obtain ⟨k, hk⟩ := hpm
    have hdvd : p ∣ 2 * m := ⟨2 * k, by rw [hk]; ring⟩
    rw [hMfac]
    exact Nat.modEq_zero_iff_dvd.mpr hdvd
  -- q1*q2 = 2*(m/p) mod p
  have hA : q1 * q2 ≡ 2 * (m / p) [MOD p] := by
    have hS : (∑ r ∈ m.primeFactors, m / r) ≡ m / p [MOD p] := by
      show (∑ r ∈ m.primeFactors, m / r) % p = (m / p) % p
      exact sum_div_mod_prime_of_mem_primeFactors m p hsqm hp
    have hm0 : m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpm
    have := hm0.add (hS.mul_left 2)
    rw [hsplit]
    simpa using this
  -- q2*(q1+q2) = q1*q2 + q2^2 is divisible by p
  have hmul0 : q2 * (q1 + q2) ≡ 0 [MOD p] := by
    have h := hsum0.mul_left q2
    simpa using h
  have hcong : q2 ^ 2 + 2 * (m / p) ≡ 0 [MOD p] := by
    have h1 : q2 ^ 2 + 2 * (m / p) ≡ q2 ^ 2 + q1 * q2 [MOD p] := hA.symm.add_left (q2 ^ 2)
    have h2 : q2 ^ 2 + q1 * q2 = q2 * (q1 + q2) := by ring
    exact h1.trans (by rw [h2]; exact hmul0)
  exact Nat.modEq_zero_iff_dvd.mp hcong
-- simp.AI include end: odd_branch_local_congruence_two_clean

theorem odd_branch_local_neg_two_clean_odd (m q1 q2 p : ℕ) (hm : 2 ≤ m)
    (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hp : p ∈ m.primeFactors) (hp2 : p ≠ 2) : p ∣ q1 ^ 2 + 2 * (m / p) := by
  have hq2cong := odd_branch_local_congruence_two_clean m q1 q2 p hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit hp hp2
  have hpm : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
  have hsumdvd : p ∣ q1 + q2 := by
    obtain ⟨k, hk⟩ := hpm
    have hdvd : p ∣ 2 * m := ⟨2 * k, by rw [hk]; ring⟩
    rwa [hMfac]
  have hzsum : ((q1 : ZMod p) + (q2 : ZMod p)) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (q1 + q2) p).mpr hsumdvd
    simpa only [Nat.cast_add] using h
  have hq1eq : (q1 : ZMod p) = -(q2 : ZMod p) := by
    have h := eq_neg_of_add_eq_zero_left hzsum
    exact h
  have hsqz : ((q1 ^ 2 : ℕ) : ZMod p) = ((q2 ^ 2 : ℕ) : ZMod p) := by
    have h := congrArg (fun x : ZMod p => x ^ 2) hq1eq
    simpa [Nat.cast_pow] using h
  have hq2z : ((q2 ^ 2 + 2 * (m / p) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (q2 ^ 2 + 2 * (m / p)) p).mpr hq2cong
  have hq2split : ((q2 ^ 2 : ℕ) : ZMod p) + ((2 * (m / p) : ℕ) : ZMod p) = 0 := by
    simpa only [Nat.cast_add] using hq2z
  have hgoalz : ((q1 ^ 2 + 2 * (m / p) : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add, hsqz]
    exact hq2split
  exact (ZMod.natCast_eq_zero_iff (q1 ^ 2 + 2 * (m / p)) p).mp hgoalz
