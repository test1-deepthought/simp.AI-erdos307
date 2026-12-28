import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_912521b24bdf44f217278f64 : ((∀ (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P) (hrQ : r ∈ Q) (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1) ∧ (∀ (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (r : ℕ) (hdiff : (r ∈ P ∧ r ∉ Q) ∨ (r ∈ Q ∧ r ∉ P)) (hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1)) → (∀ (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hr : ∃ r, (r ∈ P ∨ r ∈ Q) ∧ ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1) := by
  intro h
  have h1 : ∀ (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P) (hrQ : r ∈ Q) (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1 := h.1
  have h2 : ∀ (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (r : ℕ) (hdiff : (r ∈ P ∧ r ∉ Q) ∨ (r ∈ Q ∧ r ∉ P)) (hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1 := h.2
  intro P Q hP hQ hr hprod
  rcases hr with ⟨r, hrPQ, hmax⟩
  by_cases hPmem : r ∈ P
  · by_cases hQmem : r ∈ Q
    · exact (h1 P Q r hP hQ hPmem hQmem (fun s hs => hmax s (Or.inl hs)) (fun s hs => hmax s (Or.inr hs))) hprod
    · exact (h2 P Q hP hQ r (Or.inl ⟨hPmem, hQmem⟩) hmax) hprod
  · by_cases hQmem : r ∈ Q
    · exact (h2 P Q hP hQ r (Or.inr ⟨hQmem, hPmem⟩) hmax) hprod
    · exact False.elim (hrPQ.elim (fun hp => hPmem hp) (fun hq => hQmem hq))
