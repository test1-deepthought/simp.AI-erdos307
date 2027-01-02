import Mathlib

theorem odd_branch_q1_eq_three_D_mod9 (m q1 q2 : ℕ)
    (hm : 2 ≤ m)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) :
    (∑ r ∈ m.primeFactors, m / r) % 9 = (7 * m) % 9 := by
  let D : ℕ := ∑ r ∈ m.primeFactors, m / r
  have h2 : 2 * D + 9 = 5 * m := by
    have h : 3 * q2 = m + 2 * D := by simpa [hq1eq, D] using hsplit
    rw [hq1eq] at hMfac
    omega
  have hDcast : (2 : ZMod 9) * ((D : ℕ) : ZMod 9) = 5 * (m : ZMod 9) := by
    have hcast : (((2 * D + 9 : ℕ)) : ZMod 9) = (((5 * m : ℕ)) : ZMod 9) := by
      exact congrArg (fun x : ℕ => (x : ZMod 9)) h2
    have h9 : (9 : ZMod 9) = 0 := by decide
    push_cast at hcast
    rw [h9] at hcast
    simpa using hcast
  have hmul := congrArg (fun x : ZMod 9 => x * 5) hDcast
  have hL : ((2 : ZMod 9) * ((D : ℕ) : ZMod 9)) * 5 = ((D : ℕ) : ZMod 9) := by
    have e : (2 : ZMod 9) * ((D : ℕ) : ZMod 9) * 5 = ((D : ℕ) : ZMod 9) * (2 * 5) := by ring
    rw [e]
    have h25 : (2 * 5 : ZMod 9) = 1 := by
      have e2 : (2 * 5 : ZMod 9) = ((10 : ℕ) : ZMod 9) := by push_cast; ring
      rw [e2]
      exact (ZMod.natCast_eq_natCast_iff 10 1 9).mpr (by decide)
    rw [h25]; ring
  have hR : (5 * (m : ZMod 9)) * 5 = (7 : ZMod 9) * (m : ZMod 9) := by
    have e : (5 * (m : ZMod 9)) * 5 = ((25 : ℕ) : ZMod 9) * (m : ZMod 9) := by push_cast; ring
    rw [e]
    have h25 : ((25 : ℕ) : ZMod 9) = ((7 : ℕ) : ZMod 9) :=
      (ZMod.natCast_eq_natCast_iff 25 7 9).mpr (by decide)
    rw [h25]; ring
  have hD7 : ((D : ℕ) : ZMod 9) = (7 : ZMod 9) * (m : ZMod 9) := by
    rw [hL, hR] at hmul
    exact hmul
  have hZ3 : ((D : ℕ) : ZMod 9) = ((7 * m : ℕ) : ZMod 9) := by
    rw [hD7]; push_cast; ring
  have hMe := (ZMod.natCast_eq_natCast_iff D (7 * m) 9).mp hZ3
  exact hMe

theorem odd_branch_q1_eq_three_recip_class_mod9 (m q1 q2 : ℕ)
    (hm : 2 ≤ m) (h3 : ¬ 3 ∣ m)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) :
    (∑ p ∈ m.primeFactors, p ^ 5) % 9 = 7 := by
  have hD9 : (∑ r ∈ m.primeFactors, m / r) % 9 = (7 * m) % 9 :=
    odd_branch_q1_eq_three_D_mod9 m q1 q2 hm hMfac hsplit hq1eq
  have hterm : ∀ p ∈ m.primeFactors, (m / p) % 9 = (m * p ^ 5) % 9 := by
    intro p hp
    have hpPrime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpDvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp3 : p ≠ 3 := by
      intro h; exact h3 (h ▸ hpDvd)
    have hnd3 : ¬ p ∣ 3 := by
      intro h
      rcases (Nat.dvd_prime Nat.prime_three).mp h with h1 | h3'
      · exact hpPrime.ne_one h1
      · exact hp3 h3'
    have hco3 : Nat.Coprime p 3 := (hpPrime.coprime_iff_not_dvd).mpr hnd3
    have hco9 : Nat.Coprime p 9 := by
      have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [h9]
      exact hco3.pow_right 2
    have hp6 : p ^ 6 % 9 = 1 := by
      have h := Nat.ModEq.pow_totient hco9
      have h9t : (9 : ℕ).totient = 6 := by decide
      rw [h9t] at h
      have h' : p ^ 6 % 9 = 1 % 9 := h
      simpa using h'
    have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpDvd
    have hstep : m * p ^ 5 = (m / p) * p ^ 6 := by
      calc m * p ^ 5 = (p * (m / p)) * p ^ 5 := by rw [hmul]
        _ = (m / p) * p ^ 6 := by ring
    have hcong : (m * p ^ 5) % 9 = (m / p) % 9 := by
      rw [hstep, Nat.mul_mod, hp6, Nat.mul_one, Nat.mod_mod]
    exact hcong.symm
  have hsum_cast : ((∑ p ∈ m.primeFactors, m / p : ℕ) : ZMod 9)
      = (m : ZMod 9) * (∑ p ∈ m.primeFactors, ((p : ZMod 9) ^ 5)) := by
    rw [Nat.cast_sum]
    have htermz : ∀ p ∈ m.primeFactors,
        ((m / p : ℕ) : ZMod 9) = (m : ZMod 9) * ((p : ZMod 9) ^ 5) := by
      intro p hp
      have hc := (ZMod.natCast_eq_natCast_iff (m / p) (m * p ^ 5) 9).mpr (hterm p hp)
      rw [hc]
      push_cast
      ring
    rw [Finset.sum_congr rfl htermz]
    rw [Finset.mul_sum]
  have hDz : ((∑ p ∈ m.primeFactors, m / p : ℕ) : ZMod 9)
      = (m : ZMod 9) * 7 := by
    have h := (ZMod.natCast_eq_natCast_iff (∑ p ∈ m.primeFactors, m / p) (7 * m) 9).mpr hD9
    push_cast at h ⊢
    rw [h]; ring
  have hco : Nat.Coprime m 9 := by
    have hco3 : Nat.Coprime m 3 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_three.coprime_iff_not_dvd.mpr h3
    have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [h9]
    exact hco3.pow_right 2
  have hm_unit : IsUnit (m : ZMod 9) := (ZMod.isUnit_iff_coprime m 9).mpr hco
  have hmeq : (m : ZMod 9) * (∑ p ∈ m.primeFactors, ((p : ZMod 9) ^ 5))
      = (m : ZMod 9) * 7 := by
    rw [← hsum_cast, hDz]
  have hfinal_z : (∑ p ∈ m.primeFactors, ((p : ZMod 9) ^ 5)) = 7 :=
    IsUnit.mul_left_cancel hm_unit hmeq
  have hcastL : ((∑ p ∈ m.primeFactors, p ^ 5 : ℕ) : ZMod 9) = (7 : ZMod 9) := by
    rw [Nat.cast_sum]
    have hterm5 : ∀ p ∈ m.primeFactors, ((p ^ 5 : ℕ) : ZMod 9) = ((p : ZMod 9) ^ 5) := by
      intro p hp; push_cast; ring
    rw [Finset.sum_congr rfl hterm5]
    exact hfinal_z
  have hfin := (ZMod.natCast_eq_natCast_iff (∑ p ∈ m.primeFactors, p ^ 5) 7 9).mp hcastL
  have hfin' : (∑ p ∈ m.primeFactors, p ^ 5) % 9 = 7 % 9 := hfin
  simpa using hfin'
