theorem odd_branch_square_split_consumer (m q1 q2 : ℕ) (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) :
    ∃ s : ℕ, s ∈ m.primeFactors ∧ ∀ t ∈ m.primeFactors, s ≤ t := by
  have hnonempty : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  refine ⟨m.primeFactors.min' hnonempty, Finset.min'_mem _ _, ?_⟩
  intro t ht
  exact Finset.min'_le _ t ht
