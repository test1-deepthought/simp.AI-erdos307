-- simp.AI include begin: even_branch_three_dvd_reduction sha256=c68c54ee9aa622e2edcf67986d003bc0f438a0aa1be37a2e59eb84e1ee849418
theorem even_branch_three_dvd_reduction (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (h3 : 3 ∣ M) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    3 * (∑ p ∈ (M / 3).primeFactors, (M / 3) / p) = 5 * (M / 3) - 4 := by
  have hmul : 3 * (M / 3) = M := Nat.mul_div_cancel' h3
  have hM3ne : M / 3 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    omega
  have h3pf : (3 : ℕ).primeFactors = {3} := by
    ext x
    rw [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hpx, hxdvd, -⟩
      have hxle : x ≤ 3 := Nat.le_of_dvd (by norm_num) hxdvd
      have hx2 : 2 ≤ x := hpx.two_le
      interval_cases x
      · norm_num at hxdvd
      · rfl
    · rintro rfl
      exact ⟨by norm_num, dvd_refl 3, by norm_num⟩
  have h3notin : (3 : ℕ) ∉ (M / 3).primeFactors := by
    intro hmem
    rw [Nat.mem_primeFactors] at hmem
    obtain ⟨hpp, hdiv, -⟩ := hmem
    have hsqdvd : 3 * 3 ∣ M := by
      obtain ⟨k, hk⟩ := hdiv
      refine ⟨k, ?_⟩
      rw [← hmul, hk]
      ring
    exact ((Nat.squarefree_iff_prime_squarefree.mp hsq) 3 (by norm_num)) hsqdvd
  have hpf : M.primeFactors = {3} ∪ (M / 3).primeFactors := by
    calc M.primeFactors = (3 * (M / 3)).primeFactors := by rw [hmul]
      _ = (3 : ℕ).primeFactors ∪ (M / 3).primeFactors :=
            Nat.primeFactors_mul (by norm_num) hM3ne
      _ = {3} ∪ (M / 3).primeFactors := by rw [h3pf]
  have hdisj : Disjoint ({3} : Finset ℕ) (M / 3).primeFactors := by
    rw [Finset.disjoint_singleton_left]
    exact h3notin
  have hsum : (∑ p ∈ M.primeFactors, M / p)
      = M / 3 + ∑ p ∈ (M / 3).primeFactors, M / p := by
    rw [hpf, Finset.sum_union hdisj]
    simp
  have hterm : ∀ p ∈ (M / 3).primeFactors, M / p = 3 * ((M / 3) / p) := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpp, hpd, -⟩ := hp
    have hpos : 0 < p := hpp.pos
    have hM3eq : M / 3 = p * ((M / 3) / p) := (Nat.mul_div_cancel' hpd).symm
    have hMeq : M = p * (3 * ((M / 3) / p)) := by
      calc M = 3 * (M / 3) := hmul.symm
        _ = 3 * (p * ((M / 3) / p)) := congrArg (fun t => 3 * t) hM3eq
        _ = p * (3 * ((M / 3) / p)) := by ring
    conv_lhs => rw [hMeq]
    exact Nat.mul_div_cancel_left _ hpos
  have hsum2 : (∑ p ∈ M.primeFactors, M / p)
      = M / 3 + 3 * (∑ p ∈ (M / 3).primeFactors, (M / 3) / p) := by
    rw [hsum]
    have hh : (∑ p ∈ (M / 3).primeFactors, M / p)
        = ∑ p ∈ (M / 3).primeFactors, 3 * ((M / 3) / p) :=
      Finset.sum_congr rfl (fun p hp => hterm p hp)
    rw [hh, ← Finset.mul_sum]
  have heq : M / 3 + 3 * (∑ p ∈ (M / 3).primeFactors, (M / 3) / p) = 2 * M - 4 := by
    rw [← hsum2]
    exact h
  have h2 : 2 * M = 2 * (3 * (M / 3)) := by rw [hmul]
  rw [h2] at heq
  omega
-- simp.AI include end: even_branch_three_dvd_reduction

theorem even_branch_three_dvd_recip_sum (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hodd : Odd M) (h3 : 3 ∣ M) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∑ p ∈ (M / 3).primeFactors, ((p : ℚ)⁻¹)) =
      5 / 3 - 4 / (3 * ((M / 3 : ℕ) : ℚ)) := by
  have hred := even_branch_three_dvd_reduction M hM hsq hodd h3 h
  have hmul : 3 * (M / 3) = M := Nat.mul_div_cancel' h3
  have hM3ne : M / 3 ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
  have hM3ge : 1 ≤ M / 3 := Nat.one_le_iff_ne_zero.mpr hM3ne
  have hcat : ((5 * (M / 3) - 4 : ℕ) : ℚ) = 5 * ((M / 3 : ℕ) : ℚ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hredQ : (3 : ℚ) * (∑ p ∈ (M / 3).primeFactors, ((M / 3 / p : ℕ) : ℚ)) =
      (5 : ℚ) * ((M / 3 : ℕ) : ℚ) - 4 := by
    have hcast := congrArg (fun n : ℕ => (n : ℚ)) hred
    push_cast at hcast
    rw [hcat] at hcast
    exact hcast
  have hterm : ∀ p ∈ (M / 3).primeFactors,
      ((M / 3 / p : ℕ) : ℚ) = ((M / 3 : ℕ) : ℚ) * (p : ℚ)⁻¹ := by
    intro p hp
    have hp' := hp
    rw [Nat.mem_primeFactors] at hp'
    obtain ⟨hpp, hpd, -⟩ := hp'
    have hpq : (p : ℚ) * ((M / 3 / p : ℕ) : ℚ) = ((M / 3 : ℕ) : ℚ) := by
      have hnat : p * (M / 3 / p) = M / 3 := Nat.mul_div_cancel' hpd
      exact_mod_cast hnat
    have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    rw [show ((M / 3 / p : ℕ) : ℚ) = ((M / 3 : ℕ) : ℚ) / (p : ℚ) from by
      rw [eq_div_iff hpne, mul_comm]; exact hpq, div_eq_mul_inv]
  have hsumcast : (∑ p ∈ (M / 3).primeFactors, ((M / 3 / p : ℕ) : ℚ)) =
      ((M / 3 : ℕ) : ℚ) * (∑ p ∈ (M / 3).primeFactors, ((p : ℚ)⁻¹)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p hp => hterm p hp)
  have hEq : 3 * (((M / 3 : ℕ) : ℚ) * (∑ p ∈ (M / 3).primeFactors, ((p : ℚ)⁻¹))) =
      5 * ((M / 3 : ℕ) : ℚ) - 4 := by rw [← hsumcast]; exact hredQ
  have hM3q : ((M / 3 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hM3ne
  have hTval : (∑ p ∈ (M / 3).primeFactors, ((p : ℚ)⁻¹)) =
      (5 * ((M / 3 : ℕ) : ℚ) - 4) / (3 * ((M / 3 : ℕ) : ℚ)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hM3q)]
    calc (∑ p ∈ (M / 3).primeFactors, ((p : ℚ)⁻¹)) * (3 * ((M / 3 : ℕ) : ℚ))
        = 3 * (((M / 3 : ℕ) : ℚ) * (∑ p ∈ (M / 3).primeFactors, ((p : ℚ)⁻¹))) := by ring
      _ = 5 * ((M / 3 : ℕ) : ℚ) - 4 := hEq
  rw [hTval]
  field_simp
