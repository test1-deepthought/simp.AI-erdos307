theorem witness_search_reciprocal_ratio_bound (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b ∧ b ∣ ∏ p ∈ P, p ∧ (∑ q ∈ Q, (q : ℚ)⁻¹) = (b : ℚ) / a := by
  have key : ∀ (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q) →
      ∃ a b : ℕ, b ≠ 0 ∧ Nat.Coprime a b ∧ (∑ q ∈ S, (q : ℚ)⁻¹) = (a : ℚ) / (b : ℚ) ∧ b ∣ ∏ q ∈ S, q := by
    intro S hS
    set D : ℕ := ∏ q ∈ S, q with hD
    set N : ℕ := ∑ q ∈ S, D / q with hN
    have hDpos : 0 < D := Finset.prod_pos (fun q hq => (hS q hq).pos)
    have hterm : ∀ q ∈ S, (q : ℚ)⁻¹ * (D : ℚ) = ((D / q : ℕ) : ℚ) := by
      intro q hq
      have hqD : q ∣ D := Finset.dvd_prod_of_mem (fun x => x) hq
      have hDmul : (D : ℚ) = (q : ℚ) * ((D / q : ℕ) : ℚ) := by
        have h := Nat.mul_div_cancel' hqD
        calc (D : ℚ) = ((q * (D / q) : ℕ) : ℚ) := by rw [h]
          _ = (q : ℚ) * ((D / q : ℕ) : ℚ) := by push_cast; ring
      rw [hDmul]
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hS q hq).ne_zero
      field_simp
    have hsum : (∑ q ∈ S, (q : ℚ)⁻¹) * (D : ℚ) = (N : ℚ) := by
      rw [Finset.sum_mul]
      have h1 : ∑ x ∈ S, (x : ℚ)⁻¹ * (D : ℚ) = ∑ x ∈ S, ((D / x : ℕ) : ℚ) :=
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
    have hs_eq : (∑ q ∈ S, (q : ℚ)⁻¹) = (N : ℚ) / (D : ℚ) :=
      (eq_div_iff hD0).mpr hsum
    rw [hs_eq, hNg, hDg]
    field_simp
  obtain ⟨a, b, hb0, hcop, heqP, hbD⟩ := key P hP
  obtain ⟨c, d, hd0, hcop2, heqQ, hdD⟩ := key Q hQ
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hmul : (a : ℚ) * (c : ℚ) = (b : ℚ) * (d : ℚ) := by
    have h := hprod
    rw [heqP, heqQ, div_mul_div_comm, div_eq_iff (mul_ne_zero hbq hdq)] at h
    simpa using h
  have hN : a * c = b * d := by
    have := hmul
    push_cast at this
    exact_mod_cast this
  have hbdvd : b ∣ c := by
    have h1 : b ∣ a * c := ⟨d, hN⟩
    exact (hcop.symm).dvd_of_dvd_mul_left h1
  obtain ⟨k, hk⟩ := hbdvd
  have hdk : d = a * k := by
    have h1 : a * (b * k) = b * d := by rw [← hk, hN]
    have h2 : b * (a * k) = b * d := by
      rw [← mul_assoc, mul_comm b a, mul_assoc]
      exact h1
    exact (Nat.mul_left_cancel (Nat.pos_of_ne_zero hb0) h2).symm
  have hk1 : k = 1 := by
    have hkk : k ∣ Nat.gcd c d := Nat.dvd_gcd ⟨b, by rw [hk]; ring⟩ ⟨a, by rw [hdk]; ring⟩
    rw [hcop2] at hkk
    exact Nat.dvd_one.mp hkk
  have hc : c = b := by rw [hk, hk1, mul_one]
  have hd : d = a := by rw [hdk, hk1, mul_one]
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at heqP
    have hz : (∑ q ∈ P, (q : ℚ)⁻¹) = 0 := by rw [heqP]; norm_num
    rw [hz, zero_mul] at hprod
    norm_num at hprod
  refine ⟨a, b, Nat.pos_of_ne_zero ha0, Nat.pos_of_ne_zero hb0, hcop, heqP, hbD, ?_⟩
  rw [heqQ, hc, hd]