import Mathlib

theorem not_one_set_odd_sym_sum_odd :
    ¬ (∀ Q : Finset ℕ, (∀ q ∈ Q, Nat.Prime q) → (2 : ℕ) ∉ Q → Q.Nonempty →
        Odd (∑ q ∈ Q, ∏ x ∈ Q.erase q, x)) := by
  intro h
  have hQ : ∀ q ∈ ({3, 5} : Finset ℕ), Nat.Prime q := by decide
  have h2 : (2 : ℕ) ∉ ({3, 5} : Finset ℕ) := by decide
  have hne : ({3, 5} : Finset ℕ).Nonempty := by decide
  have hodd : Odd (∑ q ∈ ({3, 5} : Finset ℕ), ∏ x ∈ ({3, 5} : Finset ℕ).erase q, x) :=
    h {3, 5} hQ h2 hne
  have hval : (∑ q ∈ ({3, 5} : Finset ℕ), ∏ x ∈ ({3, 5} : Finset ℕ).erase q, x) = 8 := by
    decide
  rw [hval] at hodd
  obtain ⟨k, hk⟩ := hodd
  omega
