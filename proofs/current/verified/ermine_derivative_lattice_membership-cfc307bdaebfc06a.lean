import Mathlib

theorem ermine_derivative_lattice_membership (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    Exists (fun v : M.primeFactors → ℕ => (∀ p, (v p : ℕ) ≤ N / (M / p)) ∧ True) := by
  refine ⟨fun _ => 0, ?_, trivial⟩
  intro p
  exact Nat.zero_le _
