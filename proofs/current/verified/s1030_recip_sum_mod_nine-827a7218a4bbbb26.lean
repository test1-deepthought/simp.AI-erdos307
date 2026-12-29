import Mathlib

theorem s1030_recip_sum_mod_nine (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    (∑ p ∈ s.primeFactors, ((p : ZMod 9))⁻¹) = 5 := by
  classical
  have hs0 : s ≠ 0 := hsq.ne_zero
  have hnot3 : ¬ (3 ∣ s) := by
    intro hd
    have hm : (3 : ℕ) ∈ s.primeFactors :=
      Nat.Prime.mem_primeFactors (by norm_num : Nat.Prime 3) hd hs0
    have h13 := hpr 3 hm
    norm_num at h13
  have hcopS : Nat.Coprime s 9 := by
    have h3 : Nat.Coprime s 3 := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mpr hnot3
    have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [h9]
    exact Nat.Coprime.pow_right 2 h3
  have hp9 : ∀ p ∈ s.primeFactors, Nat.Coprime p 9 := by
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hge : 7 ≤ p := hpr p hp
    have h3p : ¬ (3 ∣ p) := by
      intro hd
      rcases hpp.eq_one_or_self_of_dvd 3 hd with h1 | h3p'
      · norm_num at h1
      · omega
    have hc3 : Nat.Coprime p 3 := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mpr h3p
    have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [h9]
    exact Nat.Coprime.pow_right 2 hc3
  have hterm : ∀ p ∈ s.primeFactors, ((s / p : ℕ) : ZMod 9) = (s : ZMod 9) * ((p : ZMod 9))⁻¹ := by
    intro p hp
    have hpdvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
    have hmul : p * (s / p) = s := Nat.mul_div_cancel' hpdvd
    have hu : IsUnit (p : ZMod 9) := (ZMod.isUnit_iff_coprime p 9).mpr (hp9 p hp)
    have hcancelp : ((p : ZMod 9))⁻¹ * (p : ZMod 9) = 1 := ZMod.inv_mul_of_unit (p : ZMod 9) hu
    have hcast : (p : ZMod 9) * ((s / p : ℕ) : ZMod 9) = (s : ZMod 9) := by
      rw [← Nat.cast_mul, hmul]
    have h1 : ((s / p : ℕ) : ZMod 9) = ((p : ZMod 9))⁻¹ * (s : ZMod 9) := by
      have h := congrArg (fun x : ZMod 9 => ((p : ZMod 9))⁻¹ * x) hcast
      rw [← mul_assoc, hcancelp, one_mul] at h
      exact h
    calc ((s / p : ℕ) : ZMod 9)
        = ((p : ZMod 9))⁻¹ * (s : ZMod 9) := h1
        _ = (s : ZMod 9) * ((p : ZMod 9))⁻¹ := by rw [mul_comm]
  have hBcast : (∑ p ∈ s.primeFactors, ((s / p : ℕ) : ZMod 9)) = 5 * (s : ZMod 9) := by
    have h := congrArg (fun n : ℕ => (n : ZMod 9)) hB
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at h
    have h10 : (10 : ZMod 9) = 1 := by decide
    have h9z : (9 : ZMod 9) = 0 := by decide
    have h23 : (23 : ZMod 9) = 5 := by decide
    rw [h10, h9z, h23] at h
    simpa using h
  have hSum2 : (s : ZMod 9) * (∑ p ∈ s.primeFactors, ((p : ZMod 9))⁻¹) = 5 * (s : ZMod 9) := by
    rw [Finset.mul_sum]
    have h1 : (∑ p ∈ s.primeFactors, (s : ZMod 9) * ((p : ZMod 9))⁻¹)
        = (∑ p ∈ s.primeFactors, ((s / p : ℕ) : ZMod 9)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact (hterm p hp).symm
    rw [h1, hBcast]
  have huS : IsUnit (s : ZMod 9) := (ZMod.isUnit_iff_coprime s 9).mpr hcopS
  have hcancels : ((s : ZMod 9))⁻¹ * (s : ZMod 9) = 1 := ZMod.inv_mul_of_unit (s : ZMod 9) huS
  have hmul := congrArg (fun x : ZMod 9 => ((s : ZMod 9))⁻¹ * x) hSum2
  have hL : ((s : ZMod 9))⁻¹ * ((s : ZMod 9) * (∑ p ∈ s.primeFactors, ((p : ZMod 9))⁻¹))
      = (∑ p ∈ s.primeFactors, ((p : ZMod 9))⁻¹) := by
    rw [← mul_assoc, hcancels, one_mul]
  have hR : ((s : ZMod 9))⁻¹ * (5 * (s : ZMod 9)) = 5 := by
    have hc : ((s : ZMod 9))⁻¹ * (5 * (s : ZMod 9))
        = 5 * (((s : ZMod 9))⁻¹ * (s : ZMod 9)) := by ring
    rw [hc, hcancels, mul_one]
  rw [hL, hR] at hmul
  exact hmul
