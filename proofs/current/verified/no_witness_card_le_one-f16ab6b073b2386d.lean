theorem no_witness_card_le_one (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hPc : P.card ≤ 1) (hQc : Q.card ≤ 1) : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1 := by
  have key : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → S.card ≤ 1 → (∑ p ∈ S, (p : ℚ)⁻¹) ≤ 1 / 2 := by
    intro S hS hc
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
      rw [hS0]
      norm_num
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      subst hp
      rw [Finset.sum_singleton]
      have hp2 : 2 ≤ p := (hS p (Finset.mem_singleton.mpr rfl)).two_le
      have hp2q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hp2q
  have hP' : (∑ p ∈ P, (p : ℚ)⁻¹) ≤ 1 / 2 := key P hP hPc
  have hQ' : (∑ q ∈ Q, (q : ℚ)⁻¹) ≤ 1 / 2 := key Q hQ hQc
  have h0P : 0 ≤ (∑ p ∈ P, (p : ℚ)⁻¹) :=
    Finset.sum_nonneg (fun p hp => by positivity)
  have h0Q : 0 ≤ (∑ q ∈ Q, (q : ℚ)⁻¹) :=
    Finset.sum_nonneg (fun q hq => by positivity)
  intro h
  have hle : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≤ (1 / 2) * (1 / 2) :=
    mul_le_mul hP' hQ' h0Q (by norm_num)
  norm_num at hle
  linarith