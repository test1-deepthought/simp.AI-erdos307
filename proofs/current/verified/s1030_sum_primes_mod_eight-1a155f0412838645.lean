theorem s1030_sum_primes_mod_eight (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    Nat.ModEq 8 (2 * (∑ p ∈ s.primeFactors, p) + s) 7 := by
  classical
  set P := s.primeFactors with hP
  set d := ∑ p ∈ P, s / p with hd
  set T := ∑ p ∈ P, p with hT
  have hBeq : 10 * d + 9 = 23 * s := by
    rw [hd, hP]
    exact hB
  have hsodd2 : s % 2 = 1 := by omega
  have hsodd : Odd s := Nat.odd_iff.mpr hsodd2
  have sqeight : ∀ p : ℕ, Odd p → (p * p) % 8 = 1 := by
    intro p hp
    obtain ⟨k, rfl⟩ := hp
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
    have hsq : (2 * k + 1) * (2 * k + 1) = 8 * m + 1 := by
      have hkk : k * (k + 1) = m + m := hm
      nlinarith
    rw [hsq]
    omega
  have hkey : ∀ p ∈ P, (s / p) % 8 = (s * p) % 8 := by
    intro p hp
    have hpdvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
    have hpodd : Odd p := Odd.of_dvd_nat hsodd hpdvd
    have hpmul : p * (s / p) = s := Nat.mul_div_cancel' hpdvd
    have hp2 : (p * p) % 8 = 1 := sqeight p hpodd
    have step : s * p = (p * (s / p)) * p := by rw [hpmul]
    have hmul : s * p = (p * p) * (s / p) := by
      rw [step]; ring
    rw [hmul, Nat.mul_mod (p * p) (s / p) 8, hp2]
    omega
  have hsum : d % 8 = (s * T) % 8 := by
    have h1 : Nat.ModEq 8 (∑ p ∈ P, s / p) (∑ p ∈ P, s * p) :=
      Nat.ModEq.sum (fun p hp => hkey p hp)
    have h2 : ∑ p ∈ P, s * p = s * T := by
      rw [hT, Finset.mul_sum]
    have h3 : Nat.ModEq 8 (∑ p ∈ P, s / p) (s * T) := by
      rw [← h2]; exact h1
    rw [hd]; exact h3
  have hstep1 : (2 * d + 1) % 8 = (7 * s) % 8 := by omega
  have heven : (2 * (s * T)) % 8 = (2 * d) % 8 := by
    have a1 : (2 * (s * T)) % 8 = (2 * ((s * T) % 8)) % 8 := by
      rw [Nat.mul_mod 2 (s * T) 8]
    have a2 : (2 * d) % 8 = (2 * (d % 8)) % 8 := by
      rw [Nat.mul_mod 2 d 8]
    rw [a1, a2, ← hsum]
  have hstep2 : (2 * (s * T) + 1) % 8 = (7 * s) % 8 := by
    have b1 : (2 * (s * T) + 1) % 8 = ((2 * (s * T)) % 8 + 1) % 8 := by
      rw [Nat.add_mod (2 * (s * T)) 1 8]
    have b2 : ((2 * d) % 8 + 1) % 8 = (2 * d + 1) % 8 := by
      rw [Nat.add_mod (2 * d) 1 8]
    rw [b1, heven, b2, hstep1]
  have hs2 : (s * s) % 8 = 1 := sqeight s hsodd
  have hC : Nat.ModEq 8 (2 * (s * T) + 1) (7 * s) := hstep2
  have hmul1 : Nat.ModEq 8 ((2 * (s * T) + 1) * s) ((7 * s) * s) :=
    Nat.ModEq.mul hC (show Nat.ModEq 8 s s from rfl)
  have hL : (2 * (s * T) + 1) * s = 2 * s * s * T + s := by ring
  have hR : (7 * s) * s = 7 * (s * s) := by ring
  rw [hL, hR] at hmul1
  have hs2eq : Nat.ModEq 8 (s * s) 1 := hs2
  have hT1 : Nat.ModEq 8 ((s * s) * T) (1 * T) :=
    Nat.ModEq.mul hs2eq (show Nat.ModEq 8 T T from rfl)
  have hT2 : Nat.ModEq 8 ((s * s) * T) T := by simpa using hT1
  have hT5 : Nat.ModEq 8 (2 * s * s * T + s) (2 * T + s) := by
    have h := Nat.ModEq.mul hT2 (show Nat.ModEq 8 2 2 from rfl)
    have e1 : 2 * s * s * T + s = s * s * T * 2 + s := by ring
    have e2 : T * 2 + s = 2 * T + s := by ring
    rw [e1, ← e2]
    exact Nat.ModEq.add h (show Nat.ModEq 8 s s from rfl)
  have h7 : Nat.ModEq 8 (7 * (s * s)) 7 := by
    have h := Nat.ModEq.mul (show Nat.ModEq 8 7 7 from rfl) hs2eq
    simpa using h
  have hW : Nat.ModEq 8 (2 * T + s) 7 :=
    (Nat.ModEq.symm hT5).trans (Nat.ModEq.trans hmul1 h7)
  exact hW
