theorem one_set_numerator_dvd_witness :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧
    (5 : ℕ) ∉ ({2, 3} : Finset ℕ) ∧
    (∀ q ∈ ({2, 3} : Finset ℕ), q ≤ 5) ∧
    (5 : ℕ) ∣ ∑ q ∈ ({2, 3} : Finset ℕ), ∏ p ∈ ({2, 3} : Finset ℕ).erase q, p := by
  decide
