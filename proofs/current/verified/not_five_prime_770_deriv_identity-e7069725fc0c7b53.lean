theorem not_five_prime_770_deriv_identity :
    ¬ (∀ q : ℕ, Nat.Prime q → 13 ≤ q →
      (∑ p ∈ ({2, 5, 7, 11, q} : Finset ℕ), (2 * 5 * 7 * 11 * q) / p) = 770 + 77 * q) := by
  intro h
  have h13 := h 13 (by norm_num) (by norm_num)
  have hleft : (∑ p ∈ ({2, 5, 7, 11, 13} : Finset ℕ), (2 * 5 * 7 * 11 * 13) / p) = 10117 := by
    norm_num
  rw [hleft] at h13
  norm_num at h13
