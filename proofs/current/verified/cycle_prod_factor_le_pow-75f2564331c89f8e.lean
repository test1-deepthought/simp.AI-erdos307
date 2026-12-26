import Mathlib

theorem cycle_prod_factor_le_pow (M N : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    (∏ p ∈ M.primeFactors, p * N - M) ≤ M * N ^ M.primeFactors.card := by
  have hprod : ∀ p ∈ M.primeFactors, p ≤ M := by
    intro p hp
    exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
  have hdist : (∏ p ∈ M.primeFactors, p * N) = (∏ p ∈ M.primeFactors, p) * N ^ M.primeFactors.card := by
    rw [Finset.prod_mul_distrib]
    simp
  have hval : (∏ p ∈ M.primeFactors, p) = M := Nat.prod_primeFactors_of_squarefree hsq
  have hN : ∏ p ∈ M.primeFactors, p * N = M * N ^ M.primeFactors.card := by
    rw [hdist, hval]
  rw [hN]
  exact Nat.sub_le _ _