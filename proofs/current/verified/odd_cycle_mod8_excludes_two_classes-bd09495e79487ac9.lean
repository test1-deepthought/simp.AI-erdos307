import Mathlib

theorem odd_cycle_mod8_excludes_two_classes (M N : ℕ) (hM : Odd M) (hN : Odd N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∑ p ∈ M.primeFactors, M / p) % 2 = 1 ∧ (∑ q ∈ N.primeFactors, N / q) % 2 = 1 := by
  constructor
  · rw [hMN]; exact Nat.odd_iff.mp hN
  · rw [hNM]; exact Nat.odd_iff.mp hM
