-- simp.AI include begin: no_witness_max_le_thirteen sha256=b54c1d0c10c2d721b161346ceb78813ca24117da9a6607f4e0a13ace55fa8c50
set_option maxRecDepth 100000 in
theorem no_witness_max_le_thirteen (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ q ∈ Q, Nat.Prime q) (hP13 : ∀ p ∈ P, p ≤ 13) (hQ13 : ∀ q ∈ Q, q ≤ 13) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1 := by
  have subP : P ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
    intro p hp
    have h2 : 2 ≤ p := (hP p hp).two_le
    have h13 : p ≤ 13 := hP13 p hp
    have hpr := hP p hp
    interval_cases p <;> first | exact absurd hpr (by decide) | simp
  have subQ : Q ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
    intro q hq
    have h2 : 2 ≤ q := (hQ q hq).two_le
    have h13 : q ≤ 13 := hQ13 q hq
    have hpr := hQ q hq
    interval_cases q <;> first | exact absurd hpr (by decide) | simp
  have hbridge : ∀ T : Finset ℕ, (∀ x ∈ T, x ≠ 0) →
      (∑ p ∈ T, (p : ℚ)⁻¹)
        = ((∑ p ∈ T, ∏ q ∈ T.erase p, q : ℕ) : ℚ) / ((∏ q ∈ T, q : ℕ) : ℚ) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a T' ha ih =>
      intro hne
      have ha0 : a ≠ 0 := hne a (Finset.mem_insert_self a T')
      have hT'0 : ∀ x ∈ T', x ≠ 0 := fun x hx => hne x (Finset.mem_insert_of_mem hx)
      have ih' := ih hT'0
      have h1 : (∑ p ∈ insert a T', (p : ℚ)⁻¹)
          = (a : ℚ)⁻¹ + (∑ p ∈ T', (p : ℚ)⁻¹) := by
        rw [Finset.sum_insert ha]
      have hsum : (∑ p ∈ T', ∏ q ∈ (insert a T').erase p, q : ℕ)
          = ∑ p ∈ T', a * (∏ q ∈ T'.erase p, q : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hne' : p ≠ a := fun h => ha (h ▸ hp)
        have herase : (insert a T').erase p = insert a (T'.erase p) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxp, (hxa | hxT)⟩
            · exact Or.inl hxa
            · exact Or.inr ⟨hxp, hxT⟩
          · rintro (hxa | ⟨hxp, hxT⟩)
            · rw [hxa]; exact ⟨Ne.symm hne', Or.inl rfl⟩
            · exact ⟨hxp, Or.inr hxT⟩
        rw [herase, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      have hN : (∑ p ∈ insert a T', ∏ q ∈ (insert a T').erase p, q : ℕ)
          = (∏ q ∈ T', q : ℕ) + a * (∑ p ∈ T', ∏ q ∈ T'.erase p, q : ℕ) := by
        rw [Finset.sum_insert ha, Finset.erase_insert ha, hsum, Finset.mul_sum]
      have hD : (∏ q ∈ insert a T', q : ℕ) = a * (∏ q ∈ T', q : ℕ) := by
        rw [Finset.prod_insert ha]
      have hD'0 : (∏ q ∈ T', q : ℕ) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 (fun x hx => hT'0 x hx)
      rw [h1, ih', hN, hD]
      have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
      have hDq : ((∏ q ∈ T', q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD'0
      push_cast only [Nat.cast_add, Nat.cast_mul]
      field_simp <;> ring
  have hnat : ∀ T ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ).powerset,
      ∀ U ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ).powerset,
      (∑ p ∈ T, ∏ q ∈ T.erase p, q) * (∑ p ∈ U, ∏ q ∈ U.erase p, q)
        ≠ (∏ q ∈ T, q) * (∏ q ∈ U, q) := by
    decide
  intro h
  have hP0 : ∀ x ∈ P, x ≠ 0 := by
    intro x hx hx0
    rw [hx0] at hx
    have hmem := subP hx
    simp at hmem
  have hQ0 : ∀ x ∈ Q, x ≠ 0 := by
    intro x hx hx0
    rw [hx0] at hx
    have hmem := subQ hx
    simp at hmem
  have eP := hbridge P hP0
  have eQ := hbridge Q hQ0
  rw [eP, eQ] at h
  have hDP0 : (∏ q ∈ P, q : ℕ) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun x hx => hP0 x hx)
  have hDQ0 : (∏ q ∈ Q, q : ℕ) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun x hx => hQ0 x hx)
  have hDPq : ((∏ q ∈ P, q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hDP0
  have hDQq : ((∏ q ∈ Q, q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hDQ0
  have hN : (∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) * (∑ p ∈ Q, ∏ q ∈ Q.erase p, q)
      = (∏ q ∈ P, q) * (∏ q ∈ Q, q) := by
    have h' : ((∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) : ℚ)
          * ((∑ p ∈ Q, ∏ q ∈ Q.erase p, q : ℕ) : ℚ)
        = ((∏ q ∈ P, q : ℕ) : ℚ) * ((∏ q ∈ Q, q : ℕ) : ℚ) := by
      have hc := congrArg (fun z : ℚ => z * ((∏ q ∈ P, q : ℕ) : ℚ)
        * ((∏ q ∈ Q, q : ℕ) : ℚ)) h
      field_simp at hc
      simpa [mul_comm, mul_left_comm, mul_assoc] using hc
    exact_mod_cast h'
  exact hnat P (by rw [Finset.mem_powerset]; exact subP)
    Q (by rw [Finset.mem_powerset]; exact subQ) hN
-- simp.AI include end: no_witness_max_le_thirteen

theorem one_set_witness_max_gt_thirteen (P Q : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hrP : r ∈ P) (hrQ : r ∉ Q)
    (hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    13 < r := by
  by_contra h
  have hle : r ≤ 13 := by omega
  exact no_witness_max_le_thirteen P Q hP hQ
    (fun p hp => le_trans (hmax p (Or.inl hp)) hle)
    (fun q hq => le_trans (hmax q (Or.inr hq)) hle) hprod
