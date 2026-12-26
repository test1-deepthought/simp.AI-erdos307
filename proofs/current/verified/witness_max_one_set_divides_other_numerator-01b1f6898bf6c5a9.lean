theorem witness_max_one_set_divides_other_numerator (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (r : ℕ) (hrQ : r ∈ Q) (hrP : r ∉ P) (hmaxQ : ∀ q ∈ Q, q ≤ r) :
    ∃ a b c d : ℕ, b ≠ 0 ∧ d ≠ 0 ∧ Nat.Coprime a b ∧ Nat.Coprime c d ∧
      (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b ∧ (∑ q ∈ Q, (q : ℚ)⁻¹) = (c : ℚ) / d ∧
      r ∣ d ∧ ¬ r ∣ c ∧ r ∣ a := by
  have keyP : ∃ a b : ℕ, b ≠ 0 ∧ Nat.Coprime a b ∧
      (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / (b : ℚ) ∧ b ∣ ∏ p ∈ P, p := by
    set D : ℕ := ∏ p ∈ P, p with hD
    set N : ℕ := ∑ p ∈ P, D / p with hN
    have hDpos : 0 < D := Finset.prod_pos (fun p hp => (hP p hp).pos)
    have hterm : ∀ q ∈ P, (q : ℚ)⁻¹ * (D : ℚ) = ((D / q : ℕ) : ℚ) := by
      intro q hq
      have hqD : q ∣ D := Finset.dvd_prod_of_mem (fun x => x) hq
      have hqD' : q * (D / q) = D := Nat.mul_div_cancel' hqD
      have hDmul : (D : ℚ) = (q : ℚ) * ((D / q : ℕ) : ℚ) := by
        calc (D : ℚ) = ((q * (D / q) : ℕ) : ℚ) := by rw [hqD']
          _ = (q : ℚ) * ((D / q : ℕ) : ℚ) := by push_cast; ring
      rw [hDmul]
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hP q hq).ne_zero
      field_simp
    have hsum : (∑ q ∈ P, (q : ℚ)⁻¹) * (D : ℚ) = (N : ℚ) := by
      rw [Finset.sum_mul]
      have h1 : ∑ x ∈ P, (x : ℚ)⁻¹ * (D : ℚ) = ∑ x ∈ P, ((D / x : ℕ) : ℚ) :=
        Finset.sum_congr rfl hterm
      rw [h1, hN, Nat.cast_sum]
    have hgpos : 0 < Nat.gcd N D := Nat.gcd_pos_of_pos_right N hDpos
    have hgD : Nat.gcd N D ∣ D := Nat.gcd_dvd_right N D
    have hgN : Nat.gcd N D ∣ N := Nat.gcd_dvd_left N D
    have hdgpos : 0 < D / Nat.gcd N D := Nat.div_pos (Nat.le_of_dvd hDpos hgD) hgpos
    refine ⟨N / Nat.gcd N D, D / Nat.gcd N D, by omega, Nat.coprime_div_gcd_div_gcd hgpos, ?_,
      Nat.div_dvd_of_dvd hgD⟩
    have hDg : (D : ℚ) = (Nat.gcd N D : ℚ) * ((D / Nat.gcd N D : ℕ) : ℚ) := by
      have h := Nat.mul_div_cancel' hgD
      calc (D : ℚ) = ((Nat.gcd N D * (D / Nat.gcd N D) : ℕ) : ℚ) := by rw [h]
        _ = _ := by push_cast; ring
    have hNg : (N : ℚ) = (Nat.gcd N D : ℚ) * ((N / Nat.gcd N D : ℕ) : ℚ) := by
      have h := Nat.mul_div_cancel' hgN
      calc (N : ℚ) = ((Nat.gcd N D * (N / Nat.gcd N D) : ℕ) : ℚ) := by rw [h]
        _ = _ := by push_cast; ring
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    have hg0 : (Nat.gcd N D : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have hDne : ((D / Nat.gcd N D : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hdgpos.ne'
    have hs_eq : (∑ q ∈ P, (q : ℚ)⁻¹) = (N : ℚ) / (D : ℚ) :=
      (eq_div_iff hD0).mpr hsum
    rw [hs_eq, hNg, hDg]
    field_simp
  obtain ⟨a, b, hb0, hcop, heqP, hbD⟩ := keyP
  have hQr : Nat.Prime r := hQ r hrQ
  set D : ℕ := ∏ q ∈ Q, q with hD
  set N : ℕ := ∑ q ∈ Q, D / q with hN
  have hDpos : 0 < D := Finset.prod_pos (fun q hq => (hQ q hq).pos)
  have hterm : ∀ q ∈ Q, (q : ℚ)⁻¹ * (D : ℚ) = ((D / q : ℕ) : ℚ) := by
    intro q hq
    have hqD : q ∣ D := Finset.dvd_prod_of_mem (fun x => x) hq
    have hqD' : q * (D / q) = D := Nat.mul_div_cancel' hqD
    have hDmul : (D : ℚ) = (q : ℚ) * ((D / q : ℕ) : ℚ) := by
      calc (D : ℚ) = ((q * (D / q) : ℕ) : ℚ) := by rw [hqD']
        _ = (q : ℚ) * ((D / q : ℕ) : ℚ) := by push_cast; ring
    rw [hDmul]
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hQ q hq).ne_zero
    field_simp
  have hsum : (∑ q ∈ Q, (q : ℚ)⁻¹) * (D : ℚ) = (N : ℚ) := by
    rw [Finset.sum_mul]
    have h1 : ∑ x ∈ Q, (x : ℚ)⁻¹ * (D : ℚ) = ∑ x ∈ Q, ((D / x : ℕ) : ℚ) :=
      Finset.sum_congr rfl hterm
    rw [h1, hN, Nat.cast_sum]
  have key2 : ∀ (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q) → (∀ q ∈ S, q ≠ r) →
      ¬ r ∣ ∏ q ∈ S, q := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      rw [Finset.prod_empty]
      intro h
      have h1 : r = 1 := Nat.dvd_one.mp h
      have h2 := hQr.two_le
      omega
    | insert x s hx ih =>
      intro hS hne
      rw [Finset.prod_insert hx]
      intro hdvd
      rcases Nat.Prime.dvd_or_dvd hQr hdvd with h1 | h2
      · have he : r = x := (Nat.prime_dvd_prime_iff_eq hQr (hS x (Finset.mem_insert_self x s))).mp h1
        exact hne x (Finset.mem_insert_self x s) he.symm
      · exact ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
          (fun q hq => hne q (Finset.mem_insert_of_mem hq)) h2
  have hEr : D = r * ∏ q ∈ Q.erase r, q := by
    rw [hD]
    exact (Finset.mul_prod_erase Q (fun x => x) hrQ).symm
  have hDdiv : D / r = ∏ q ∈ Q.erase r, q := by
    rw [hEr]
    exact Nat.mul_div_cancel_left _ hQr.pos
  have hErne : ¬ r ∣ D / r := by
    rw [hDdiv]
    exact key2 (Q.erase r) (fun q hq => hQ q (Finset.mem_of_mem_erase hq))
      (fun q hq => Finset.ne_of_mem_erase hq)
  have hrD : r ∣ D := ⟨∏ x ∈ Q.erase r, x, hEr⟩
  have hErase : ∀ q ∈ Q.erase r, r ∣ D / q := by
    intro q hq
    have hqQ : q ∈ Q := Finset.mem_of_mem_erase hq
    have hqne : q ≠ r := Finset.ne_of_mem_erase hq
    have hqD : q ∣ D := Finset.dvd_prod_of_mem (fun x => x) hqQ
    have hDq : q * (D / q) = D := Nat.mul_div_cancel' hqD
    have hqprime : Nat.Prime q := hQ q hqQ
    have hnot : ¬ r ∣ q := by
      intro h
      have he : r = q := (Nat.prime_dvd_prime_iff_eq hQr hqprime).mp h
      exact hqne he.symm
    have hrDq : r ∣ q * (D / q) := by rw [hDq]; exact hrD
    rcases Nat.Prime.dvd_or_dvd hQr hrDq with h1 | h1
    · exact absurd h1 hnot
    · exact h1
  have hNsplit : N = D / r + ∑ q ∈ Q.erase r, D / q := by
    rw [hN]
    exact (Finset.add_sum_erase Q (fun q => D / q) hrQ).symm
  have hNr : ¬ r ∣ N := by
    intro hdiv
    have hSdiv : r ∣ ∑ q ∈ Q.erase r, D / q := Finset.dvd_sum hErase
    have hEq : D / r = N - ∑ q ∈ Q.erase r, D / q := by omega
    have hsub : r ∣ N - ∑ q ∈ Q.erase r, D / q := Nat.dvd_sub hdiv hSdiv
    rw [← hEq] at hsub
    exact hErne hsub
  have hgpos : 0 < Nat.gcd N D := Nat.gcd_pos_of_pos_right N hDpos
  have hgD : Nat.gcd N D ∣ D := Nat.gcd_dvd_right N D
  have hgN : Nat.gcd N D ∣ N := Nat.gcd_dvd_left N D
  have hdgpos : 0 < D / Nat.gcd N D := Nat.div_pos (Nat.le_of_dvd hDpos hgD) hgpos
  have hcnd : Nat.Coprime (N / Nat.gcd N D) (D / Nat.gcd N D) :=
    Nat.coprime_div_gcd_div_gcd hgpos
  have hDg : (D : ℚ) = (Nat.gcd N D : ℚ) * ((D / Nat.gcd N D : ℕ) : ℚ) := by
    have h := Nat.mul_div_cancel' hgD
    calc (D : ℚ) = ((Nat.gcd N D * (D / Nat.gcd N D) : ℕ) : ℚ) := by rw [h]
      _ = _ := by push_cast; ring
  have hNg : (N : ℚ) = (Nat.gcd N D : ℚ) * ((N / Nat.gcd N D : ℕ) : ℚ) := by
    have h := Nat.mul_div_cancel' hgN
    calc (N : ℚ) = ((Nat.gcd N D * (N / Nat.gcd N D) : ℕ) : ℚ) := by rw [h]
      _ = _ := by push_cast; ring
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hs_eq : (∑ q ∈ Q, (q : ℚ)⁻¹) = (N : ℚ) / (D : ℚ) :=
    (eq_div_iff hD0).mpr hsum
  have heqQ : (∑ q ∈ Q, (q : ℚ)⁻¹) = ((N / Nat.gcd N D : ℕ) : ℚ) / ((D / Nat.gcd N D : ℕ) : ℚ) := by
    rw [hs_eq, hNg, hDg]
    have hg0 : (Nat.gcd N D : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have hDne : ((D / Nat.gcd N D : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hdgpos.ne'
    field_simp
  have hrd : r ∣ D / Nat.gcd N D := by
    have hDgd : D = Nat.gcd N D * (D / Nat.gcd N D) := (Nat.mul_div_cancel' hgD).symm
    have hrD' : r ∣ Nat.gcd N D * (D / Nat.gcd N D) := by rw [← hDgd]; exact hrD
    have hnotg : ¬ r ∣ Nat.gcd N D := fun h => hNr (Nat.dvd_trans h hgN)
    rcases Nat.Prime.dvd_or_dvd hQr hrD' with h1 | h1
    · exact absurd h1 hnotg
    · exact h1
  have hnrc : ¬ r ∣ N / Nat.gcd N D := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact hNr ⟨Nat.gcd N D * k, by
      calc N = Nat.gcd N D * (N / Nat.gcd N D) := (Nat.mul_div_cancel' hgN).symm
        _ = Nat.gcd N D * (r * k) := by rw [hk]
        _ = r * (Nat.gcd N D * k) := by ring⟩
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hdq : ((D / Nat.gcd N D : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hdgpos.ne'
  have hmul : (a : ℚ) * ((N / Nat.gcd N D : ℕ) : ℚ) = (b : ℚ) * ((D / Nat.gcd N D : ℕ) : ℚ) := by
    have h := hprod
    rw [heqP, heqQ, div_mul_div_comm, div_eq_iff (mul_ne_zero hbq hdq)] at h
    simpa using h
  have hNat : a * (N / Nat.gcd N D) = b * (D / Nat.gcd N D) := by
    exact_mod_cast hmul
  have hra : r ∣ a := by
    have h1 : r ∣ a * (N / Nat.gcd N D) := by
      obtain ⟨k, hk⟩ := hrd
      exact ⟨b * k, by rw [hNat, hk]; ring⟩
    rcases Nat.Prime.dvd_or_dvd hQr h1 with h2 | h2
    · exact h2
    · exact absurd h2 hnrc
  exact ⟨a, b, N / Nat.gcd N D, D / Nat.gcd N D, hb0, by omega, hcop, hcnd, heqP, heqQ, hrd, hnrc, hra⟩