import Mathlib

theorem odd_branch_mod4_parity_split (k m : ℕ) (hk : 10 ≤ k) (h : (m + 2 * (k - 1)) % 4 = 1) : (Odd k → m % 4 = 1) ∧ (Even k → m % 4 = 3) := by
  constructor
  · intro hkodd
    obtain ⟨a, ha⟩ := hkodd
    omega
  · intro hkeven
    obtain ⟨a, ha⟩ := hkeven
    omega
