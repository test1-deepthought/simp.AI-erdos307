theorem rat_sum_shrink_step (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p) (p : ℕ) (hp : Nat.Prime p) (hpA : p ∈ A) :
    ∃ a b : ℕ, b ≠ 0 ∧ Nat.Coprime a b ∧ (∑ q ∈ A.erase p, (q : ℚ)⁻¹) = (a : ℚ) / b ∧ b ≤ ∏ q ∈ A, q - 1 := by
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
  obtain ⟨a, b, hb0, hcop, heq, hdvd⟩ := key (A.erase p) (fun q hq => hA q (Finset.mem_of_mem_erase hq))
  refine ⟨a, b, hb0, hcop, heq, ?_⟩
  have hprodA : ∏ q ∈ A, q = p * ∏ q ∈ A.erase p, q :=
    (Finset.mul_prod_erase A (fun x => x) hpA).symm
  have hE : 1 ≤ ∏ q ∈ A.erase p, q := by
    have hpos : 0 < ∏ q ∈ A.erase p, q :=
      Finset.prod_pos (fun q hq => (hA q (Finset.mem_of_mem_erase hq)).pos)
    omega
  have hle : b ≤ ∏ q ∈ A.erase p, q := Nat.le_of_dvd (by omega) hdvd
  have hppos : 2 ≤ p := hp.two_le
  have hstep : 1 ≤ (p - 1) * ∏ q ∈ A.erase p, q := by
    have h1 : 1 ≤ p - 1 := by omega
    nlinarith
  have hpE : (p - 1) * ∏ q ∈ A.erase p, q + ∏ q ∈ A.erase p, q
      = p * ∏ q ∈ A.erase p, q := by
    have h : (p - 1) + 1 = p := by omega
    calc (p - 1) * ∏ q ∈ A.erase p, q + ∏ q ∈ A.erase p, q
        = ((p - 1) + 1) * ∏ q ∈ A.erase p, q := by rw [Nat.add_mul, one_mul]
      _ = p * ∏ q ∈ A.erase p, q := by rw [h]
  rw [hprodA]
  omega