import Mathlib

theorem cycle_weighted_sum_quotient_small (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hlt : M < N) : ∀ p ∈ M.primeFactors, (N - M / p) * (M / p) ≤ N * N := by
  intro p hp
  have hdiv : M / p ≤ M := Nat.div_le_self M p
  have hltN : M / p ≤ N := le_trans hdiv (le_of_lt hlt)
  have hsub : N - M / p ≤ N := Nat.sub_le N (M / p)
  exact Nat.mul_le_mul hsub hltN