import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_32f316293fcd76298db3793a : ((∀ (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hr : ∃ r, (r ∈ P ∨ r ∈ Q) ∧ ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1)) → (¬ Erdos307) := by
  intro h1
  intro h
  obtain ⟨P, Q, hP, hQ, hprod⟩ := h
  have hne : (P ∪ Q).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (P ∪ Q) with h0 | hpos
    · exfalso
      have hP0 : P = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        intro hx
        obtain ⟨x, hx'⟩ := hx
        have hxu : x ∈ P ∪ Q := Finset.mem_union_left Q hx'
        rw [h0] at hxu
        exact Finset.notMem_empty x hxu
      have hQ0 : Q = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        intro hx
        obtain ⟨x, hx'⟩ := hx
        have hxu : x ∈ P ∪ Q := Finset.mem_union_right P hx'
        rw [h0] at hxu
        exact Finset.notMem_empty x hxu
      simp [hP0, hQ0] at hprod
    · exact hpos
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (P ∪ Q) id hne
  exact h1 P Q hP hQ ⟨r, Finset.mem_union.mp hr, fun s hs => hmax s (Finset.mem_union.mpr hs)⟩ hprod
