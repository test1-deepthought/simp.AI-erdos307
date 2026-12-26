theorem four_prime_excess_small_element_bound (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card = 4) (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) :
    (11 : ℕ) ∈ P ∨ ∃ q ∈ P, Nat.Prime q ∧ (5 : ℕ) ≤ q ∧ q ≤ 7 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h11, h57⟩ := hcon
  have hbig : ∀ p ∈ P, p = 2 ∨ p = 3 ∨ 13 ≤ p := by
    intro p hp
    have hn : p ≠ 2 → p ≠ 3 → 13 ≤ p := by
      intro hn2 hn3
      by_contra hlt
      have hp12 : p ≤ 12 := by omega
      have h2le : 2 ≤ p := (hP p hp).two_le
      interval_cases p
      · exact absurd rfl hn2
      · exact absurd rfl hn3
      · exact absurd (hP _ hp) (by norm_num)
      · exact absurd (h57 5 hp (by norm_num) (by norm_num)) (by norm_num)
      · exact absurd (hP _ hp) (by norm_num)
      · exact absurd (h57 7 hp (by norm_num) (by norm_num)) (by norm_num)
      · exact absurd (hP _ hp) (by norm_num)
      · exact absurd (hP _ hp) (by norm_num)
      · exact absurd (hP _ hp) (by norm_num)
      · exact absurd hp h11
      · exact absurd (hP _ hp) (by norm_num)
    by_cases h2 : p = 2
    · exact Or.inl h2
    · by_cases h3 : p = 3
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr (hn h2 h3))
  have hge_of : ∀ p ∈ P, p ≠ 2 → p ≠ 3 → 13 ≤ p := by
    intro p hp h2 h3
    rcases hbig p hp with hh | hh | hh
    · exact absurd hh h2
    · exact absurd hh h3
    · exact hh
  have key : ∀ X : Finset ℕ, (∀ p ∈ X, 13 ≤ p) →
      ∑ p ∈ X, (p : ℚ)⁻¹ ≤ (X.card : ℚ) * (1 / 13) := by
    intro X hX
    have h1 : ∀ p ∈ X, (p : ℚ)⁻¹ ≤ (1 / 13 : ℚ) := by
      intro p hp
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hX p hp)
    calc ∑ p ∈ X, (p : ℚ)⁻¹ ≤ ∑ _p ∈ X, (1 / 13 : ℚ) := Finset.sum_le_sum h1
      _ = (X.card : ℚ) * (1 / 13) := by simp [Finset.sum_const, nsmul_eq_mul]
  by_cases h2P : (2 : ℕ) ∈ P <;> by_cases h3P : (3 : ℕ) ∈ P
  · have hge : ∀ p ∈ (P.erase 2).erase 3, 13 ≤ p := by
      intro p hp
      have h1 := Finset.mem_erase.mp hp
      have h2 := Finset.mem_erase.mp h1.2
      exact hge_of p h2.2 h2.1 h1.1
    have hc : ((P.erase 2).erase 3).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by norm_num, h3P⟩),
        Finset.card_erase_of_mem h2P, hcard]
    have hb := key _ hge
    rw [hc] at hb
    have hs1 : (2 : ℚ)⁻¹ + ∑ p ∈ P.erase 2, (p : ℚ)⁻¹ = ∑ p ∈ P, (p : ℚ)⁻¹ :=
      Finset.add_sum_erase P (fun p : ℕ => (p : ℚ)⁻¹) h2P
    have hs2 : (3 : ℚ)⁻¹ + ∑ p ∈ (P.erase 2).erase 3, (p : ℚ)⁻¹
        = ∑ p ∈ P.erase 2, (p : ℚ)⁻¹ :=
      Finset.add_sum_erase (P.erase 2) (fun p : ℕ => (p : ℚ)⁻¹)
        (Finset.mem_erase.mpr ⟨by norm_num, h3P⟩)
    rw [← hs1, ← hs2] at h
    norm_num at h hb
    linarith
  · have hge : ∀ p ∈ P.erase 2, 13 ≤ p := by
      intro p hp
      have h1 := Finset.mem_erase.mp hp
      exact hge_of p h1.2 h1.1 (fun hh => h3P (hh ▸ h1.2))
    have hc : (P.erase 2).card = 3 := by
      rw [Finset.card_erase_of_mem h2P, hcard]
    have hb := key _ hge
    rw [hc] at hb
    have hs1 : (2 : ℚ)⁻¹ + ∑ p ∈ P.erase 2, (p : ℚ)⁻¹ = ∑ p ∈ P, (p : ℚ)⁻¹ :=
      Finset.add_sum_erase P (fun p : ℕ => (p : ℚ)⁻¹) h2P
    rw [← hs1] at h
    norm_num at h hb
    linarith
  · have hge : ∀ p ∈ P.erase 3, 13 ≤ p := by
      intro p hp
      have h1 := Finset.mem_erase.mp hp
      exact hge_of p h1.2 (fun hh => h2P (hh ▸ h1.2)) h1.1
    have hc : (P.erase 3).card = 3 := by
      rw [Finset.card_erase_of_mem h3P, hcard]
    have hb := key _ hge
    rw [hc] at hb
    have hs1 : (3 : ℚ)⁻¹ + ∑ p ∈ P.erase 3, (p : ℚ)⁻¹ = ∑ p ∈ P, (p : ℚ)⁻¹ :=
      Finset.add_sum_erase P (fun p : ℕ => (p : ℚ)⁻¹) h3P
    rw [← hs1] at h
    norm_num at h hb
    linarith
  · have hge : ∀ p ∈ P, 13 ≤ p := fun p hp =>
      hge_of p hp (fun hh => h2P (hh ▸ hp)) (fun hh => h3P (hh ▸ hp))
    have hb := key _ hge
    rw [hcard] at hb
    norm_num at hb
    linarith
