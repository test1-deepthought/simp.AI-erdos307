theorem no_witness_max_le_five (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ q ∈ Q, Nat.Prime q) (hP5 : ∀ p ∈ P, p ≤ 5) (hQ5 : ∀ q ∈ Q, q ≤ 5) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1 := by
  have subP : P ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    have hpr := hP p hp
    have h2 : 2 ≤ p := hpr.two_le
    have h5 : p ≤ 5 := hP5 p hp
    have hne : p ≠ 4 := by
      rintro rfl
      exact absurd hpr (by norm_num : ¬ Nat.Prime 4)
    interval_cases p <;> simp_all
  have subQ : Q ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro q hq
    have hpr := hQ q hq
    have h2 : 2 ≤ q := hpr.two_le
    have h5 : q ≤ 5 := hQ5 q hq
    have hne : q ≠ 4 := by
      rintro rfl
      exact absurd hpr (by norm_num : ¬ Nat.Prime 4)
    interval_cases q <;> simp_all
  have e23 : (∑ p ∈ ({2, 3} : Finset ℕ), (p : ℚ)⁻¹) = 5 / 6 := by
    simp [Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have e25 : (∑ p ∈ ({2, 5} : Finset ℕ), (p : ℚ)⁻¹) = 7 / 10 := by
    simp [Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have e35 : (∑ p ∈ ({3, 5} : Finset ℕ), (p : ℚ)⁻¹) = 8 / 15 := by
    simp [Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have e235 : (∑ p ∈ ({2, 3, 5} : Finset ℕ), (p : ℚ)⁻¹) = 31 / 30 := by
    simp [Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have bnd : ∀ T : Finset ℕ, T ⊆ ({2, 3, 5} : Finset ℕ) →
      (∑ p ∈ T, (p : ℚ)⁻¹) ≤ 31 / 30 := by
    intro T hT
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hT
      (fun x _ _ => by positivity : ∀ x ∈ ({2, 3, 5} : Finset ℕ), x ∉ T → (0 : ℚ) ≤ (x : ℚ)⁻¹)
    rw [e235] at hle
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
  have hSPle : (∑ p ∈ P, (p : ℚ)⁻¹) ≤ 31 / 30 := bnd P subP
  have hSQle : (∑ q ∈ Q, (q : ℚ)⁻¹) ≤ 31 / 30 := bnd Q subQ
  have hSPeq : (∑ p ∈ P, (p : ℚ)⁻¹) = 1 / (∑ q ∈ Q, (q : ℚ)⁻¹) := by
    rw [eq_div_iff (ne_of_gt hSQgt)]
    exact h
  have hSQeq : (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 / (∑ p ∈ P, (p : ℚ)⁻¹) := by
    rw [eq_div_iff (ne_of_gt hSPgt)]
    rw [mul_comm]
    exact h
  have hgeP : (30 / 31 : ℚ) ≤ ∑ p ∈ P, (p : ℚ)⁻¹ := by
    rw [hSPeq]
    have h1 := one_div_le_one_div_of_le hSQgt hSQle
    have e : (1 : ℚ) / (31 / 30) = 30 / 31 := by norm_num
    linarith [h1, e]
  have hgeQ : (30 / 31 : ℚ) ≤ ∑ q ∈ Q, (q : ℚ)⁻¹ := by
    rw [hSQeq]
    have h1 := one_div_le_one_div_of_le hSPgt hSPle
    have e : (1 : ℚ) / (31 / 30) = 30 / 31 := by norm_num
    linarith [h1, e]
  have mem5 : (5 : ℕ) ∈ P := by
    by_contra h5
    have hsub : P ⊆ ({2, 3} : Finset ℕ) := by
      intro x hx
      have hx' := subP hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hx h5
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => by positivity : ∀ x ∈ ({2, 3} : Finset ℕ), x ∉ P → (0 : ℚ) ≤ (x : ℚ)⁻¹)
    rw [e23] at hle
    linarith [hle, hgeP]
  have mem3 : (3 : ℕ) ∈ P := by
    by_contra h3
    have hsub : P ⊆ ({2, 5} : Finset ℕ) := by
      intro x hx
      have hx' := subP hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · simp
      · exact absurd hx h3
      · simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => by positivity : ∀ x ∈ ({2, 5} : Finset ℕ), x ∉ P → (0 : ℚ) ≤ (x : ℚ)⁻¹)
    rw [e25] at hle
    linarith [hle, hgeP]
  have mem2 : (2 : ℕ) ∈ P := by
    by_contra h2mem
    have hsub : P ⊆ ({3, 5} : Finset ℕ) := by
      intro x hx
      have hx' := subP hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · exact absurd hx h2mem
      · simp
      · simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => by positivity : ∀ x ∈ ({3, 5} : Finset ℕ), x ∉ P → (0 : ℚ) ≤ (x : ℚ)⁻¹)
    rw [e35] at hle
    linarith [hle, hgeP]
  have mem5Q : (5 : ℕ) ∈ Q := by
    by_contra h5
    have hsub : Q ⊆ ({2, 3} : Finset ℕ) := by
      intro x hx
      have hx' := subQ hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hx h5
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => by positivity : ∀ x ∈ ({2, 3} : Finset ℕ), x ∉ Q → (0 : ℚ) ≤ (x : ℚ)⁻¹)
    rw [e23] at hle
    linarith [hle, hgeQ]
  have mem3Q : (3 : ℕ) ∈ Q := by
    by_contra h3
    have hsub : Q ⊆ ({2, 5} : Finset ℕ) := by
      intro x hx
      have hx' := subQ hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · simp
      · exact absurd hx h3
      · simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => by positivity : ∀ x ∈ ({2, 5} : Finset ℕ), x ∉ Q → (0 : ℚ) ≤ (x : ℚ)⁻¹)
    rw [e25] at hle
    linarith [hle, hgeQ]
  have mem2Q : (2 : ℕ) ∈ Q := by
    by_contra h2mem
    have hsub : Q ⊆ ({3, 5} : Finset ℕ) := by
      intro x hx
      have hx' := subQ hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · exact absurd hx h2mem
      · simp
      · simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => by positivity : ∀ x ∈ ({3, 5} : Finset ℕ), x ∉ Q → (0 : ℚ) ≤ (x : ℚ)⁻¹)
    rw [e35] at hle
    linarith [hle, hgeQ]
  have hPset : P = {2, 3, 5} := by
    refine Finset.Subset.antisymm subP ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem2
    · exact mem3
    · exact mem5
  have hQset : Q = {2, 3, 5} := by
    refine Finset.Subset.antisymm subQ ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem2Q
    · exact mem3Q
    · exact mem5Q
  rw [hPset, hQset, e235] at h
  norm_num at h
