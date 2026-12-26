-- witness_max_ge_eleven is placed after its dependency no_witness_max_le_seven

-- simp.AI include begin: no_witness_max_le_seven sha256=59c4c3144ecb5d13b8387d4447901cfd5fbf1d35fa173f9f9778ac672faa2d8d
theorem no_witness_max_le_seven (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ q ∈ Q, Nat.Prime q) (hP7 : ∀ p ∈ P, p ≤ 7) (hQ7 : ∀ q ∈ Q, q ≤ 7) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1 := by
  have subP : P ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    intro p hp
    have hpr := hP p hp
    have h2 : 2 ≤ p := hpr.two_le
    have h7 : p ≤ 7 := hP7 p hp
    have hn4 : p ≠ 4 := by
      rintro rfl
      exact absurd hpr (by norm_num : ¬ Nat.Prime 4)
    have hn6 : p ≠ 6 := by
      rintro rfl
      exact absurd hpr (by norm_num : ¬ Nat.Prime 6)
    interval_cases p <;> simp_all
  have subQ : Q ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    intro q hq
    have hpr := hQ q hq
    have h2 : 2 ≤ q := hpr.two_le
    have h7 : q ≤ 7 := hQ7 q hq
    have hn4 : q ≠ 4 := by
      rintro rfl
      exact absurd hpr (by norm_num : ¬ Nat.Prime 4)
    have hn6 : q ≠ 6 := by
      rintro rfl
      exact absurd hpr (by norm_num : ¬ Nat.Prime 6)
    interval_cases q <;> simp_all
  have e23 : (∑ p ∈ ({2, 3} : Finset ℕ), (p : ℚ)⁻¹) = 5 / 6 := by
    simp [Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have e235 : (∑ p ∈ ({2, 3, 5} : Finset ℕ), (p : ℚ)⁻¹) = 31 / 30 := by
    simp [Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have e237 : (∑ p ∈ ({2, 3, 7} : Finset ℕ), (p : ℚ)⁻¹) = 41 / 42 := by
    simp [Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have e2357 : (∑ p ∈ ({2, 3, 5, 7} : Finset ℕ), (p : ℚ)⁻¹) = 247 / 210 := by
    simp [Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have e357 : (∑ p ∈ ({3, 5, 7} : Finset ℕ), (p : ℚ)⁻¹) = 71 / 105 := by
    simp [Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have e257 : (∑ p ∈ ({2, 5, 7} : Finset ℕ), (p : ℚ)⁻¹) = 59 / 70 := by
    simp [Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have bnd : ∀ T : Finset ℕ, T ⊆ ({2, 3, 5, 7} : Finset ℕ) →
      (∑ p ∈ T, (p : ℚ)⁻¹) ≤ 247 / 210 := by
    intro T hT
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hT
      (fun x _ _ => by positivity :
        ∀ x ∈ ({2, 3, 5, 7} : Finset ℕ), x ∉ T → (0 : ℚ) ≤ (x : ℚ)⁻¹)
    rw [e2357] at hle
    exact hle
  intro h
  by_cases hPne : P = ∅
  · rw [hPne] at h
    simp at h
  by_cases hQne : Q = ∅
  · rw [hQne] at h
    simp at h
  obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.2 hPne
  obtain ⟨q0, hq0⟩ := Finset.nonempty_iff_ne_empty.2 hQne
  have hSPgt : (0 : ℚ) < ∑ p ∈ P, (p : ℚ)⁻¹ :=
    Finset.sum_pos (fun x hx => by
      have hx' := hP x hx
      have hpos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx'.pos
      positivity) ⟨p0, hp0⟩
  have hSQgt : (0 : ℚ) < ∑ q ∈ Q, (q : ℚ)⁻¹ :=
    Finset.sum_pos (fun x hx => by
      have hx' := hQ x hx
      have hpos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx'.pos
      positivity) ⟨q0, hq0⟩
  have hSPle : (∑ p ∈ P, (p : ℚ)⁻¹) ≤ 247 / 210 := bnd P subP
  have hSQle : (∑ q ∈ Q, (q : ℚ)⁻¹) ≤ 247 / 210 := bnd Q subQ
  have hSPeq : (∑ p ∈ P, (p : ℚ)⁻¹) = 1 / (∑ q ∈ Q, (q : ℚ)⁻¹) := by
    rw [eq_div_iff (ne_of_gt hSQgt)]
    exact h
  have hSQeq : (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 / (∑ p ∈ P, (p : ℚ)⁻¹) := by
    rw [eq_div_iff (ne_of_gt hSPgt)]
    rw [mul_comm]
    exact h
  have hgeP : (210 / 247 : ℚ) ≤ ∑ p ∈ P, (p : ℚ)⁻¹ := by
    rw [hSPeq]
    have h1 := one_div_le_one_div_of_le hSQgt hSQle
    have e : (1 : ℚ) / (247 / 210) = 210 / 247 := by norm_num
    linarith [h1, e]
  have hgeQ : (210 / 247 : ℚ) ≤ ∑ q ∈ Q, (q : ℚ)⁻¹ := by
    rw [hSQeq]
    have h1 := one_div_le_one_div_of_le hSPgt hSPle
    have e : (1 : ℚ) / (247 / 210) = 210 / 247 := by norm_num
    linarith [h1, e]
  have key : ∀ T : Finset ℕ, T ⊆ ({2, 3, 5, 7} : Finset ℕ) →
      (210 / 247 : ℚ) ≤ (∑ p ∈ T, (p : ℚ)⁻¹) →
      (∑ p ∈ T, (p : ℚ)⁻¹) = 31 / 30 ∨ (∑ p ∈ T, (p : ℚ)⁻¹) = 41 / 42 ∨
        (∑ p ∈ T, (p : ℚ)⁻¹) = 247 / 210 := by
    intro T hT hge
    have h2 : (2 : ℕ) ∈ T := by
      by_contra hc
      have hsub : T ⊆ ({3, 5, 7} : Finset ℕ) := by
        intro x hx
        have hx' := hT hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        rcases hx' with rfl | rfl | rfl | rfl
        · exact absurd hx hc
        · simp
        · simp
        · simp
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => by positivity :
          ∀ x ∈ ({3, 5, 7} : Finset ℕ), x ∉ T → (0 : ℚ) ≤ (x : ℚ)⁻¹)
      rw [e357] at hle
      linarith [hle, hge]
    have h3 : (3 : ℕ) ∈ T := by
      by_contra hc
      have hsub : T ⊆ ({2, 5, 7} : Finset ℕ) := by
        intro x hx
        have hx' := hT hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        rcases hx' with rfl | rfl | rfl | rfl
        · simp
        · exact absurd hx hc
        · simp
        · simp
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => by positivity :
          ∀ x ∈ ({2, 5, 7} : Finset ℕ), x ∉ T → (0 : ℚ) ≤ (x : ℚ)⁻¹)
      rw [e257] at hle
      linarith [hle, hge]
    have h57 : (5 : ℕ) ∈ T ∨ (7 : ℕ) ∈ T := by
      by_contra hc
      push_neg at hc
      obtain ⟨h5c, h7c⟩ := hc
      have hsub : T ⊆ ({2, 3} : Finset ℕ) := by
        intro x hx
        have hx' := hT hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        rcases hx' with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hx h5c
        · exact absurd hx h7c
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => by positivity :
          ∀ x ∈ ({2, 3} : Finset ℕ), x ∉ T → (0 : ℚ) ≤ (x : ℚ)⁻¹)
      rw [e23] at hle
      linarith [hle, hge]
    rcases h57 with h5 | h7
    · by_cases h7' : (7 : ℕ) ∈ T
      · have hTeq : T = {2, 3, 5, 7} := by
          refine Finset.Subset.antisymm hT ?_
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact h2
          · exact h3
          · exact h5
          · exact h7'
        rw [hTeq, e2357]
        norm_num
      · have hTeq : T = {2, 3, 5} := by
          refine Finset.Subset.antisymm ?_ ?_
          · intro x hx
            have hx' := hT hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
            rcases hx' with rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · exact absurd hx h7'
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact h2
            · exact h3
            · exact h5
        rw [hTeq, e235]
        norm_num
    · by_cases h5' : (5 : ℕ) ∈ T
      · have hTeq : T = {2, 3, 5, 7} := by
          refine Finset.Subset.antisymm hT ?_
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact h2
          · exact h3
          · exact h5'
          · exact h7
        rw [hTeq, e2357]
        norm_num
      · have hTeq : T = {2, 3, 7} := by
          refine Finset.Subset.antisymm ?_ ?_
          · intro x hx
            have hx' := hT hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
            rcases hx' with rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact absurd hx h5'
            · simp
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact h2
            · exact h3
            · exact h7
        rw [hTeq, e237]
        norm_num
  have hPv := key P subP hgeP
  have hQv := key Q subQ hgeQ
  rcases hPv with h1 | h1 | h1 <;> rcases hQv with h2 | h2 | h2 <;>
    rw [h1, h2] at h <;> norm_num at h
-- simp.AI include end: no_witness_max_le_seven
theorem witness_max_ge_eleven (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ q ∈ Q, Nat.Prime q) (hr : (r ∈ P ∨ r ∈ Q) ∧ ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) : 11 ≤ r := by
  by_contra hlt
  have hrpr : Nat.Prime r := by
    rcases hr.1 with h | h
    · exact hP r h
    · exact hQ r h
  have hr2 : 2 ≤ r := hrpr.two_le
  have n4 : r ≠ 4 := by
    rintro rfl
    exact absurd hrpr (by norm_num : ¬ Nat.Prime 4)
  have n6 : r ≠ 6 := by
    rintro rfl
    exact absurd hrpr (by norm_num : ¬ Nat.Prime 6)
  have n8 : r ≠ 8 := by
    rintro rfl
    exact absurd hrpr (by norm_num : ¬ Nat.Prime 8)
  have n9 : r ≠ 9 := by
    rintro rfl
    exact absurd hrpr (by norm_num : ¬ Nat.Prime 9)
  have n10 : r ≠ 10 := by
    rintro rfl
    exact absurd hrpr (by norm_num : ¬ Nat.Prime 10)
  have hrmem : r ∈ ({2, 3, 5, 7} : Finset ℕ) := by
    interval_cases r <;> simp_all
  have hrleq : r ≤ 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrmem
    rcases hrmem with rfl | rfl | rfl | rfl <;> norm_num
  have hP7 : ∀ p ∈ P, p ≤ 7 := by
    intro p hp
    have h1 := hr.2 p (Or.inl hp)
    omega
  have hQ7 : ∀ q ∈ Q, q ≤ 7 := by
    intro q hq
    have h1 := hr.2 q (Or.inr hq)
    omega
  exact absurd hprod (no_witness_max_le_seven P Q hP hQ hP7 hQ7)
