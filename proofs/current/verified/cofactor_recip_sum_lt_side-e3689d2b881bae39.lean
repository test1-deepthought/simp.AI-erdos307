
theorem cofactor_recip_sum_lt_side (M p : ℕ) (hM : Squarefree M) (hp : p ∈ M.primeFactors) :
    (∑ r ∈ (M / p).primeFactors, (r : ℚ)⁻¹) = (∑ r ∈ M.primeFactors, (r : ℚ)⁻¹) - (p : ℚ)⁻¹ ∧
    (∑ r ∈ (M / p).primeFactors, (r : ℚ)⁻¹) < ∑ r ∈ M.primeFactors, (r : ℚ)⁻¹ := by
  have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hg : Nat.gcd M p = p := Nat.gcd_eq_right hdvd
  have hpf : (M / p).primeFactors = M.primeFactors.erase p := by
    have h1 : (M / p).primeFactors = M.primeFactors \ p.primeFactors := by
      have h := Nat.primeFactors_div_gcd (m := M) (n := p) hM hpp.ne_zero
      rwa [hg] at h
    rw [h1, Nat.Prime.primeFactors hpp]
    ext x
    simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    tauto
  have hsum : (∑ r ∈ (M / p).primeFactors, (r : ℚ)⁻¹) = (∑ r ∈ M.primeFactors, (r : ℚ)⁻¹) - (p : ℚ)⁻¹ := by
    rw [hpf, eq_sub_iff_add_eq]
    exact Finset.sum_erase_add M.primeFactors (fun r : ℕ => (r : ℚ)⁻¹) hp
  refine ⟨hsum, ?_⟩
  have hpos : (0 : ℚ) < (p : ℚ)⁻¹ := by
    have : (0 : ℕ) < p := hpp.pos
    exact inv_pos.mpr (by exact_mod_cast this)
  linarith [hsum]
