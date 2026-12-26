import Mathlib

private lemma key3 (x y z : ℕ) (hx : Nat.Prime x) (hy : Nat.Prime y) (hz : Nat.Prime z)
    (hxy : x < y) (hyz : y < z)
    (h : (1 : ℚ) < (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹) :
    x = 2 ∧ y = 3 ∧ z = 5 := by
  have hx2 : 2 ≤ x := hx.two_le
  have hy2 : 2 ≤ y := hy.two_le
  have hz2 : 2 ≤ z := hz.two_le
  have hx_eq : x = 2 := by
    by_contra hne
    have hx3 : 3 ≤ x := by omega
    have hy4 : 4 ≤ y := by omega
    have hy4' : y ≠ 4 := by rintro rfl; exact absurd hy (by decide)
    have hy5 : 5 ≤ y := by omega
    have hz6 : 6 ≤ z := by omega
    have hz6' : z ≠ 6 := by rintro rfl; exact absurd hz (by decide)
    have hz7 : 7 ≤ z := by omega
    have h1 : ((x : ℚ))⁻¹ ≤ ((3 : ℚ))⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hx3)
    have h2 : ((y : ℚ))⁻¹ ≤ ((5 : ℚ))⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hy5)
    have h3' : ((z : ℚ))⁻¹ ≤ ((7 : ℚ))⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hz7)
    have hc : (1 : ℚ) < (3 : ℚ)⁻¹ + (5 : ℚ)⁻¹ + (7 : ℚ)⁻¹ := by linarith
    norm_num at hc
  have hy_eq : y = 3 := by
    by_contra hne
    have hy3 : 3 ≤ y := by omega
    have hy4 : y ≠ 4 := by rintro rfl; exact absurd hy (by decide)
    have hy5 : 5 ≤ y := by omega
    have hz6 : 6 ≤ z := by omega
    have hz6' : z ≠ 6 := by rintro rfl; exact absurd hz (by decide)
    have hz7 : 7 ≤ z := by omega
    have h1 : ((y : ℚ))⁻¹ ≤ ((5 : ℚ))⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hy5)
    have h2 : ((z : ℚ))⁻¹ ≤ ((7 : ℚ))⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hz7)
    have hc : (1 : ℚ) < (2 : ℚ)⁻¹ + (5 : ℚ)⁻¹ + (7 : ℚ)⁻¹ := by
      have h' := h
      rw [hx_eq] at h'
      linarith
    norm_num at hc
  have hz_eq : z = 5 := by
    have hzlo : ((6 : ℚ))⁻¹ < (z : ℚ)⁻¹ := by
      have h' := h
      rw [hx_eq, hy_eq] at h'
      linarith
    have hzlt : z < 6 := by
      by_contra hge
      have hge' : (6 : ℕ) ≤ z := by omega
      have hcast : ((6 : ℚ)) ≤ (z : ℚ) := by exact_mod_cast hge'
      have := inv_anti₀ (by norm_num : (0:ℚ) < 6) hcast
      linarith
    have hz4 : z ≠ 4 := by rintro rfl; exact absurd hz (by decide)
    omega
  exact ⟨hx_eq, hy_eq, hz_eq⟩

theorem deficiency_card_three (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hcard : P.card = 3)
    (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) :
    (∑ q ∈ (∑ p ∈ P, (∏ r ∈ P, r) / p).primeFactors,
      (∑ p ∈ P, (∏ r ∈ P, r) / p) / q) < ∏ r ∈ P, r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have ha : Nat.Prime a := hP a (by simp)
  have hb : Nat.Prime b := hP b (by simp)
  have hc : Nat.Prime c := hP c (by simp)
  have hsum : (1 : ℚ) < (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ := by
    have h' := h
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton] at h'
    linarith
  have hset : ({a, b, c} : Finset ℕ) = {2, 3, 5} := by
    rcases lt_or_gt_of_ne hab with hab' | hba
    · rcases lt_or_gt_of_ne hbc with hbc' | hcb
      · have h' := key3 a b c ha hb hc hab' hbc' (by linarith)
        rw [h'.1, h'.2.1, h'.2.2]
        try decide
      · rcases lt_or_gt_of_ne hac with hac' | hca
        · have h' := key3 a c b ha hc hb hac' hcb (by linarith)
          rw [h'.1, h'.2.2, h'.2.1]
          try decide
        · have h' := key3 c a b hc ha hb hca hab' (by linarith)
          rw [h'.2.1, h'.2.2, h'.1]
          try decide
    · rcases lt_or_gt_of_ne hbc with hbc' | hcb
      · rcases lt_or_gt_of_ne hac with hac' | hca
        · have h' := key3 b a c hb ha hc hba hac' (by linarith)
          rw [h'.2.1, h'.1, h'.2.2]
          try decide
        · have h' := key3 b c a hb hc ha hbc' hca (by linarith)
          rw [h'.2.2, h'.1, h'.2.1]
          try decide
      · have h' := key3 c b a hc hb ha hcb hba (by linarith)
        rw [h'.2.2, h'.2.1, h'.1]
        try decide
  rw [hset]
  have e1 : (∏ r ∈ ({2, 3, 5} : Finset ℕ), r) = 30 := by decide
  have e2 : (∑ p ∈ ({2, 3, 5} : Finset ℕ), (30 : ℕ) / p) = 31 := by decide
  rw [e1, e2, Nat.Prime.primeFactors (by norm_num : Nat.Prime 31)]
  norm_num
