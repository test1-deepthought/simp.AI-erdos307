import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

set_option autoImplicit false in
theorem simp_cert_d4ee243e8607da46717e5101 : ((∀ (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (r : ℕ) (hdiff : (r ∈ P ∧ r ∉ Q) ∨ (r ∈ Q ∧ r ∉ P)) (hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1) ∧ (∀ (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hr : (r ∈ P ∨ r ∈ Q) ∧ ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r) (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1), ¬ (r ∈ P ∧ r ∈ Q)) ∧ (∀ (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) (r : ℕ) (hPne : P.Nonempty) (hQne : Q.Nonempty), ∃ r : ℕ, (r ∈ P ∨ r ∈ Q) ∧ (∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r) ∧ ¬(r ∈ P ∧ r ∈ Q))) → (¬ Erdos307) := by
  intro h
  have h1 : ∀ (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (r : ℕ) (hdiff : (r ∈ P ∧ r ∉ Q) ∨ (r ∈ Q ∧ r ∉ P)) (hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r), (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1 := h.1
  have h2 : ∀ (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hr : (r ∈ P ∨ r ∈ Q) ∧ ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r) (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1), ¬ (r ∈ P ∧ r ∈ Q) := h.2.1
  have h3 : ∀ (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) (r : ℕ) (hPne : P.Nonempty) (hQne : Q.Nonempty), ∃ r : ℕ, (r ∈ P ∨ r ∈ Q) ∧ (∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r) ∧ ¬(r ∈ P ∧ r ∈ Q) := h.2.2
  intro h
  rcases h with ⟨P, Q, hP, hQ, hprod⟩
  have hPne : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty] at hprod
    simp at hprod
  have hQne : Q.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty] at hprod
    simp at hprod
  obtain ⟨r, hmem, hmax, hnb⟩ := h3 P Q hP hQ hprod 0 hPne hQne
  have hdiff : (r ∈ P ∧ r ∉ Q) ∨ (r ∈ Q ∧ r ∉ P) := by
    rcases hmem with h | h
    · exact Or.inl ⟨h, fun hQ' => hnb ⟨h, hQ'⟩⟩
    · exact Or.inr ⟨h, fun hP' => hnb ⟨hP', h⟩⟩
  exact h1 P Q hP hQ r hdiff hmax hprod
