import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_a4e479db81a78d7ce6fd8455 : ((∀ (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hr : ∃ r, (r ∈ P ∨ r ∈ Q) ∧ ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1)) → (¬ Erdos307) := by
  intro h1
  intro hE
  simp only [Erdos307] at hE
  obtain ⟨P, Q, hP, hQ, hprod⟩ := hE
  have hne : (P ∪ Q).Nonempty := by
    rcases Finset.eq_empty_or_nonempty P with hP0 | hPne
    · rw [hP0] at hprod
      simp at hprod
    · obtain ⟨x, hx⟩ := hPne
      exact ⟨x, Finset.mem_union_left _ hx⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (P ∪ Q) id hne
  exact h1 P Q hP hQ ⟨r, Finset.mem_union.mp hr, fun s hs => hmax s (Finset.mem_union.mpr hs)⟩ hprod
