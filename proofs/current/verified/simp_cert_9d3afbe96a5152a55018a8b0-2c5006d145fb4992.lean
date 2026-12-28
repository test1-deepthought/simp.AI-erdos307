import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_9d3afbe96a5152a55018a8b0 : ((∀ (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (r : ℕ) (hrP : r ∈ P) (hrQ : r ∉ Q) (hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1)) → (∀ (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (r : ℕ) (hdiff : (r ∈ P ∧ r ∉ Q) ∨ (r ∈ Q ∧ r ∉ P)) (hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1) := by
  intro h1
  intro P Q hP hQ r hdiff hmax
  rcases hdiff with ⟨hrP, hrQ⟩ | ⟨hrQ, hrP⟩
  · exact h1 P Q hP hQ r hrP hrQ hmax
  · have hmax' : ∀ s, (s ∈ Q ∨ s ∈ P) → s ≤ r := by
      intro s hs
      rcases hs with hs | hs
      · exact hmax s (Or.inr hs)
      · exact hmax s (Or.inl hs)
    have h := h1 Q P hQ hP r hrQ hrP hmax'
    simpa [mul_comm] using h
