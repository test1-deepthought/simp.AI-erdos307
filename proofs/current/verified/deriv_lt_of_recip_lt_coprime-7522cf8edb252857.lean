
theorem deriv_lt_of_recip_lt_coprime (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hsq : Squarefree (∏ p ∈ P, p))
    (hsum : (∑ p ∈ P, (p : ℚ)⁻¹) < 1) :
    (∑ p ∈ P, (∏ r ∈ P, r) / p) < ∏ p ∈ P, p := by
  set M := ∏ r ∈ P, r with hM
  rcases Finset.eq_empty_or_nonempty P with hPe | hPne
  · subst hPe
    simp [hM]
  · have hMpos : 0 < M := Finset.prod_pos fun p hp => (hP p hp).pos
    have hMne : (M : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hMpos)
    have hmul : (M : ℚ) * (∑ p ∈ P, (p : ℚ)⁻¹)
        = ((∑ p ∈ P, (∏ r ∈ P, r) / p : ℕ) : ℚ) := by
      rw [Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp0 : p ≠ 0 := (hP p hp).ne_zero
      have hdvd : p ∣ M := Finset.dvd_prod_of_mem _ hp
      have hcast : ((M / p : ℕ) : ℚ) = (M : ℚ) / p := Nat.cast_div hdvd (by exact_mod_cast hp0)
      rw [hcast]
      field_simp
    have hlt : (M : ℚ) * (∑ p ∈ P, (p : ℚ)⁻¹) < (M : ℚ) := by
      have := mul_lt_mul_of_pos_left hsum (show (0 : ℚ) < (M : ℚ) from by positivity)
      simpa using this
    rw [hmul] at hlt
    have hlt2 : (∑ p ∈ P, (∏ r ∈ P, r) / p : ℕ) < M := by exact_mod_cast hlt
    simpa [hM] using hlt2
