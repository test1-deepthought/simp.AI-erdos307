import Mathlib

theorem odd_branch_q1_eq_three_five_prime_sum_mod3 (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) (h5 : (5 : ℕ) ∈ m.primeFactors) :
    (∑ p ∈ m.primeFactors, p) % 3 = 1 := by
  have hq2eq : q2 = 2 * m - 3 := by omega
  have hq2gt3 : 3 < q2 := by omega
  have hm3 : m % 3 ≠ 0 := by
    intro hmod
    have h3dvd : 3 ∣ m := Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨t, ht⟩ := h3dvd
    have h3dvdq : 3 ∣ q2 := by
      refine ⟨2 * t - 1, ?_⟩
      omega
    have hq2eq3 : q2 = 3 := by
      rcases (Nat.dvd_prime hq2).mp h3dvdq with h | h
      · omega
      · exact h.symm
    omega
  let D : ℕ := ∑ r ∈ m.primeFactors, m / r
  let S : ℕ := ∑ p ∈ m.primeFactors, p
  have hgiuga : 2 * D + 9 = 5 * m := by
    have h : 3 * q2 = m + 2 * D := by
      simpa [hq1eq, D] using hsplit
    rw [hq2eq] at h
    omega
  have hDcast : ((D : ℕ) : ZMod 3) = (m : ZMod 3) * (∑ p ∈ m.primeFactors, (p : ZMod 3)) := by
    dsimp [D]
    rw [Nat.cast_sum]
    calc
      (∑ r ∈ m.primeFactors, ((m / r : ℕ) : ZMod 3))
          = ∑ r ∈ m.primeFactors, ((r : ZMod 3) * (m : ZMod 3)) := by
              apply Finset.sum_congr rfl
              intro p hp
              have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
              have hpne3 : p ≠ 3 := by
                intro hp3
                have h3mem : (3 : ℕ) ∈ m.primeFactors := by simpa [hp3] using hp
                have h3dvd : 3 ∣ m := Nat.dvd_of_mem_primeFactors h3mem
                exact hm3 (Nat.mod_eq_zero_of_dvd h3dvd)
              have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
              have hp0 : p % 3 ≠ 0 := by
                intro h0
                have h3dvdp : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
                rcases (Nat.dvd_prime hp_prime).mp h3dvdp with h1 | h3
                · omega
                · exact hpne3 h3.symm
              have hpmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
              have hpsq : (p : ZMod 3) ^ 2 = 1 := by
                rcases hpmod with h | h
                · have hp' : p = 3 * (p / 3) + 1 := by omega
                  have hpcast : (p : ZMod 3) = 1 := by
                    calc
                      (p : ZMod 3) = ((3 * (p / 3) + 1 : ℕ) : ZMod 3) :=
                        congrArg (fun x : ℕ => (x : ZMod 3)) hp'
                      _ = 1 := by
                        push_cast
                        have h3 : (3 : ZMod 3) = 0 :=
                          (ZMod.natCast_eq_zero_iff 3 3).mpr (by norm_num)
                        rw [h3]
                        ring
                  rw [hpcast]
                  norm_num
                · have hp' : p = 3 * (p / 3) + 2 := by omega
                  have hpcast : (p : ZMod 3) = 2 := by
                    calc
                      (p : ZMod 3) = ((3 * (p / 3) + 2 : ℕ) : ZMod 3) :=
                        congrArg (fun x : ℕ => (x : ZMod 3)) hp'
                      _ = 2 := by
                        push_cast
                        have h3 : (3 : ZMod 3) = 0 :=
                          (ZMod.natCast_eq_zero_iff 3 3).mpr (by norm_num)
                        rw [h3]
                        ring
                  rw [hpcast]
                  have h4 : ((4 : ℕ) : ZMod 3) = 1 :=
                    (ZMod.natCast_eq_natCast_iff 4 1 3).mpr (by norm_num)
                  calc
                    (2 : ZMod 3) ^ 2 = ((4 : ℕ) : ZMod 3) := by
                      rw [show (4 : ℕ) = 2 * 2 by norm_num, Nat.cast_mul]
                      ring
                    _ = 1 := h4
              have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpdvd
              have hmulZ : (p : ZMod 3) * ((m / p : ℕ) : ZMod 3) = (m : ZMod 3) := by
                rw [← Nat.cast_mul]
                exact congrArg (fun x : ℕ => (x : ZMod 3)) hmul
              calc
                ((m / p : ℕ) : ZMod 3)
                    = (p : ZMod 3) ^ 2 * ((m / p : ℕ) : ZMod 3) := by
                        rw [hpsq]; ring
                _ = (p : ZMod 3) * ((p : ZMod 3) * ((m / p : ℕ) : ZMod 3)) := by ring
                _ = (p : ZMod 3) * (m : ZMod 3) := by rw [hmulZ]
      _ = ((∑ p ∈ m.primeFactors, (p : ZMod 3)) * (m : ZMod 3)) := by
            rw [Finset.sum_mul]
      _ = (m : ZMod 3) * (∑ p ∈ m.primeFactors, (p : ZMod 3)) := by ring
  have hmz_ne : (m : ZMod 3) ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ m := (ZMod.natCast_eq_zero_iff m 3).mp h0
    exact hm3 (Nat.mod_eq_zero_of_dvd hdvd)
  have hgiugaZ : 2 * ((D : ℕ) : ZMod 3) + 9 = 5 * (m : ZMod 3) := by
    have hcast : (((2 * D + 9 : ℕ)) : ZMod 3) = (((5 * m : ℕ)) : ZMod 3) := by
      exact congrArg (fun x : ℕ => (x : ZMod 3)) hgiuga
    simpa [Nat.cast_add, Nat.cast_mul] using hcast
  have hDz : ((D : ℕ) : ZMod 3) = (m : ZMod 3) := by
    have h2ne : (2 : ZMod 3) ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 3).mp h0
      norm_num at hdvd
    have h2 : (2 : ZMod 3) * ((D : ℕ) : ZMod 3) = (2 : ZMod 3) * (m : ZMod 3) := by
      have h := hgiugaZ
      have h9 : (9 : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff 9 3).mpr (by norm_num)
      have h5 : (5 : ZMod 3) = (2 : ZMod 3) :=
        (ZMod.natCast_eq_natCast_iff 5 2 3).mpr (by norm_num)
      rw [h9, h5] at h
      simpa using h
    exact mul_left_cancel₀ h2ne h2
  have hTz : (∑ p ∈ m.primeFactors, (p : ZMod 3)) = 1 := by
    have hEq : (m : ZMod 3) * (∑ p ∈ m.primeFactors, (p : ZMod 3)) = (m : ZMod 3) * 1 := by
      rw [mul_one]
      exact hDcast.symm.trans hDz
    exact mul_left_cancel₀ hmz_ne hEq
  have hScast : ((S : ℕ) : ZMod 3) = 1 := by
    simpa [S, Nat.cast_sum] using hTz
  have hSmod : S % 3 = 1 := by
    have hmod : S ≡ 1 [MOD 3] := (ZMod.natCast_eq_natCast_iff S 1 3).mp hScast
    simpa [Nat.ModEq] using hmod
  simpa [S] using hSmod
