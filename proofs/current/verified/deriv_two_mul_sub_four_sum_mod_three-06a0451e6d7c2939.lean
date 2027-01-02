theorem deriv_two_mul_sub_four_sum_mod_three (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) (hmod : Nat.ModEq 3 M 1)
    (h3 : (3 : ℕ) ∉ M.primeFactors) : Nat.ModEq 3 (∑ q ∈ M.primeFactors, q) 1 := by
  have hterm : ∀ p ∈ M.primeFactors, ((M / p : ℕ) : ZMod 3) = (p : ZMod 3) := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hM_eq : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
    have hp_ne3 : p ≠ 3 := by rintro rfl; exact h3 hp
    have hndvd3 : ¬ (3 : ℕ) ∣ p := by
      intro hd
      rcases hp_prime.eq_one_or_self_of_dvd 3 hd with h1 | h3'
      · norm_num at h1
      · exact hp_ne3 h3'.symm
    have hpmod : p % 3 = 1 ∨ p % 3 = 2 := by
      have hlt := Nat.mod_lt p (show 0 < 3 by norm_num)
      have h0 : p % 3 ≠ 0 := fun h0 => hndvd3 (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hp0 : (p : ZMod 3) ≠ 0 := by
      have hmod' : ((p % 3 : ℕ) : ZMod 3) = (p : ZMod 3) := by rw [ZMod.natCast_mod]
      rcases hpmod with h1 | h2
      · rw [← hmod', h1]; decide
      · rw [← hmod', h2]; decide
    have hMmod : ((M : ℕ) : ZMod 3) = 1 := by
      rw [Nat.ModEq] at hmod
      rw [← ZMod.natCast_mod M 3, hmod]; norm_num
    have hcastM : ((M : ℕ) : ZMod 3) = ((M / p : ℕ) : ZMod 3) * (p : ZMod 3) := by
      rw [← Nat.cast_mul]
      congr 1
      rw [Nat.mul_comm]
      exact hM_eq.symm
    have hp2 : (p : ZMod 3) * (p : ZMod 3) = 1 := by
      have hf := ZMod.pow_card_sub_one_eq_one (p := 3) hp0
      rw [show (3 : ℕ) - 1 = 2 from rfl, pow_two] at hf
      exact hf
    have hmul : ((M / p : ℕ) : ZMod 3) * (p : ZMod 3) = (p : ZMod 3) * (p : ZMod 3) := by
      rw [← hcastM, hMmod, hp2]
    exact mul_right_cancel₀ hp0 hmul
  have hsumZ : ((∑ q ∈ M.primeFactors, M / q : ℕ) : ZMod 3)
      = ((∑ q ∈ M.primeFactors, q : ℕ) : ZMod 3) := by
    rw [Nat.cast_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun p hp => hterm p hp)
  have hsumMod : Nat.ModEq 3 (∑ q ∈ M.primeFactors, M / q) (∑ q ∈ M.primeFactors, q) :=
    (ZMod.natCast_eq_natCast_iff _ _ 3).mp hsumZ
  rw [h] at hsumMod
  have h2M : Nat.ModEq 3 (2 * M) 2 := by
    have := Nat.ModEq.mul_left 2 hmod
    simpa using this
  have h4 : Nat.ModEq 3 (4 : ℕ) 1 := by norm_num [Nat.ModEq]
  have hsub : Nat.ModEq 3 (2 * M - 4) 1 := by
    have := Nat.ModEq.sub (show 4 ≤ 2 * M by omega) (show 1 ≤ 2 by norm_num) h2M h4
    simpa using this
  exact hsumMod.symm.trans hsub
