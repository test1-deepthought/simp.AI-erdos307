theorem odd_branch_least_prime_exists (m : ℕ) (hm : 2 ≤ m) : ∃ r ∈ m.primeFactors, ∀ q ∈ m.primeFactors, r ≤ q := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image m.primeFactors id hne
  exact ⟨r, hr, fun q hq => hmin q hq⟩
