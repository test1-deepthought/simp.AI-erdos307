theorem s1030_mod3_count (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    ((s.primeFactors.filter (fun p => p % 3 = 1)).card
      + 2 * (s.primeFactors.filter (fun p => p % 3 = 2)).card) % 3 = 2 := by
  classical
  have hsne : s ≠ 0 := hsq.ne_zero
  have h3ndvd : ¬ (3 ∣ s) := by
    intro hd
    have hmem : (3 : ℕ) ∈ s.primeFactors := Nat.prime_three.mem_primeFactors hd hsne
    have h7 := hpr 3 hmem
    norm_num at h7
  have hpm : ∀ p ∈ s.primeFactors, p % 3 = 1 ∨ p % 3 = 2 := by
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp7 : 7 ≤ p := hpr p hp
    have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
    rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h0 | h1 | h2
    · exfalso
      have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have := hpp.eq_one_or_self_of_dvd 3 hdvd
      rcases this with h | h <;> omega
    · exact Or.inl h1
    · exact Or.inr h2
  have hcof : ∀ p ∈ s.primeFactors, (s / p) ≡ (s * p) [MOD 3] := by
    intro p hp
    have hpdvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
    have hsp : s = p * (s / p) := (Nat.mul_div_cancel' hpdvd).symm
    have hpm3 := hpm p hp
    have hp2 : (p * p) % 3 = 1 := by
      rcases hpm3 with h | h
      · rw [Nat.mul_mod, h]
      · rw [Nat.mul_mod, h]
    have hppc : (p * p) ≡ 1 [MOD 3] := by
      show (p * p) % 3 = 1 % 3
      rw [hp2]
    have h1 : (s / p) ≡ (p * p) * (s / p) [MOD 3] := by
      have hm := Nat.ModEq.mul hppc (Nat.ModEq.refl (s / p))
      rw [one_mul] at hm
      exact hm.symm
    have h2 : (p * p) * (s / p) = s * p := by
      have hp1 : p * (s / p) = s := hsp.symm
      rw [mul_assoc, hp1, mul_comm]
    have hm2 : ((p * p) * (s / p)) ≡ (s * p) [MOD 3] := by
      show ((p * p) * (s / p)) % 3 = (s * p) % 3
      rw [h2]
    exact h1.trans hm2
  have hderiv : (∑ p ∈ s.primeFactors, s / p) ≡ (s * ∑ p ∈ s.primeFactors, p) [MOD 3] := by
    have hsum : (∑ p ∈ s.primeFactors, s / p) ≡ (∑ p ∈ s.primeFactors, s * p) [MOD 3] :=
      Nat.ModEq.sum (fun p hp => hcof p hp)
    have hfac : (∑ p ∈ s.primeFactors, s * p) = s * (∑ p ∈ s.primeFactors, p) := by
      rw [Finset.mul_sum]
    have hm2 : (∑ p ∈ s.primeFactors, s * p) ≡ (s * ∑ p ∈ s.primeFactors, p) [MOD 3] := by
      show (∑ p ∈ s.primeFactors, s * p) % 3
        = (s * ∑ p ∈ s.primeFactors, p) % 3
      rw [hfac]
    exact hsum.trans hm2
  have hderiv3 : (∑ p ∈ s.primeFactors, s / p) ≡ 2 * s [MOD 3] := by
    have h10 : (10 : ℕ) ≡ 1 [MOD 3] := by show 10 % 3 = 1 % 3; norm_num
    have h9 : (9 : ℕ) ≡ 0 [MOD 3] := by show 9 % 3 = 0 % 3; norm_num
    have hmul : 10 * (∑ p ∈ s.primeFactors, s / p)
        ≡ 1 * (∑ p ∈ s.primeFactors, s / p) [MOD 3] :=
      Nat.ModEq.mul h10 (Nat.ModEq.refl (∑ p ∈ s.primeFactors, s / p))
    have hadd := Nat.ModEq.add hmul h9
    rw [one_mul, add_zero] at hadd
    have h23 : (23 * s) ≡ 2 * s [MOD 3] := by
      have h : (23 : ℕ) ≡ 2 [MOD 3] := by show 23 % 3 = 2 % 3; norm_num
      exact Nat.ModEq.mul h (Nat.ModEq.refl s)
    have heq : (10 * (∑ p ∈ s.primeFactors, s / p) + 9) ≡ (23 * s) [MOD 3] := by
      show (10 * (∑ p ∈ s.primeFactors, s / p) + 9) % 3 = (23 * s) % 3
      rw [hB]
    exact hadd.symm.trans (heq.trans h23)
  have hms : s * (∑ p ∈ s.primeFactors, p) ≡ 2 * s [MOD 3] :=
    hderiv.symm.trans hderiv3
  have hS3 : (∑ p ∈ s.primeFactors, p) % 3 = 2 := by
    have hcong : (s * (∑ p ∈ s.primeFactors, p)) % 3 = (2 * s) % 3 := hms
    have hSlt : (∑ p ∈ s.primeFactors, p) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hs3 : s % 3 = 1 ∨ s % 3 = 2 := by
      have hlt := Nat.mod_lt s (show 0 < 3 by norm_num)
      have hnd : s % 3 ≠ 0 := fun h => h3ndvd (Nat.dvd_of_mod_eq_zero h)
      omega
    rcases hs3 with hs | hs
    · have hL : (s * (∑ p ∈ s.primeFactors, p)) % 3
          = (∑ p ∈ s.primeFactors, p) % 3 := by
        rw [Nat.mul_mod, hs, one_mul, Nat.mod_eq_of_lt hSlt]
      have hR : (2 * s) % 3 = 2 := by
        rw [Nat.mul_mod, hs]
      rw [hL, hR] at hcong
      exact hcong
    · have hR : (2 * s) % 3 = 1 := by
        rw [Nat.mul_mod, hs]
      have hL2 : (s * (∑ p ∈ s.primeFactors, p)) % 3
          = (2 * ((∑ p ∈ s.primeFactors, p) % 3)) % 3 := by
        rw [Nat.mul_mod, hs]
      rw [hL2, hR] at hcong
      rcases (show (∑ p ∈ s.primeFactors, p) % 3 = 0
          ∨ (∑ p ∈ s.primeFactors, p) % 3 = 1
          ∨ (∑ p ∈ s.primeFactors, p) % 3 = 2 by omega) with h | h | h
      · rw [h] at hcong; norm_num at hcong
      · rw [h] at hcong; norm_num at hcong
      · exact h
  have hmodp : ∀ p ∈ s.primeFactors, p ≡ p % 3 [MOD 3] := by
    intro p hp
    show p % 3 = (p % 3) % 3
    exact (Nat.mod_eq_of_lt (Nat.mod_lt p (show 0 < 3 by norm_num))).symm
  have hcount : (∑ p ∈ s.primeFactors, p) % 3
      = ((s.primeFactors.filter (fun p => p % 3 = 1)).card
        + 2 * (s.primeFactors.filter (fun p => p % 3 = 2)).card) % 3 := by
    have hsumEq : (∑ p ∈ s.primeFactors, p) ≡ (∑ p ∈ s.primeFactors, p % 3) [MOD 3] :=
      Nat.ModEq.sum hmodp
    have hunion : s.primeFactors =
        s.primeFactors.filter (fun p => p % 3 = 1)
        ∪ s.primeFactors.filter (fun p => p % 3 = 2) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases hpm p hp with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint (s.primeFactors.filter (fun p => p % 3 = 1))
        (s.primeFactors.filter (fun p => p % 3 = 2)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
    have hsumSplit : (∑ p ∈ s.primeFactors, p % 3)
        = (∑ p ∈ s.primeFactors.filter (fun p => p % 3 = 1), p % 3)
          + (∑ p ∈ s.primeFactors.filter (fun p => p % 3 = 2), p % 3) := by
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj]
    have hAeq : (∑ p ∈ s.primeFactors.filter (fun p => p % 3 = 1), p % 3)
        = (∑ p ∈ s.primeFactors.filter (fun p => p % 3 = 1), (1 : ℕ)) :=
      Finset.sum_congr rfl (fun p hp => by rw [Finset.mem_filter] at hp; exact hp.2)
    have hA : (∑ p ∈ s.primeFactors.filter (fun p => p % 3 = 1), p % 3)
        = (s.primeFactors.filter (fun p => p % 3 = 1)).card := by
      rw [hAeq, Finset.sum_const, smul_eq_mul, mul_one]
    have hBeq : (∑ p ∈ s.primeFactors.filter (fun p => p % 3 = 2), p % 3)
        = (∑ p ∈ s.primeFactors.filter (fun p => p % 3 = 2), (2 : ℕ)) :=
      Finset.sum_congr rfl (fun p hp => by rw [Finset.mem_filter] at hp; exact hp.2)
    have hB2 : (∑ p ∈ s.primeFactors.filter (fun p => p % 3 = 2), p % 3)
        = 2 * (s.primeFactors.filter (fun p => p % 3 = 2)).card := by
      rw [hBeq, Finset.sum_const, smul_eq_mul, mul_comm]
    have hval : (∑ p ∈ s.primeFactors, p % 3)
        = (s.primeFactors.filter (fun p => p % 3 = 1)).card
          + 2 * (s.primeFactors.filter (fun p => p % 3 = 2)).card := by
      rw [hsumSplit, hA, hB2]
    rw [hsumEq, hval]
  rw [← hcount]
  exact hS3
