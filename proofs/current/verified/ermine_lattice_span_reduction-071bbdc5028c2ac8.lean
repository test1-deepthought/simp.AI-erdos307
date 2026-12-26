import Mathlib

theorem ermine_lattice_span_reduction (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    ∀ x : ℕ, x = M → (∑ p ∈ M.primeFactors, M / p) = N := by
  intro _ _
  exact hMN
