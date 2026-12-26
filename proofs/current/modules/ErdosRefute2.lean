import Mathlib

def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

theorem pf_prime (p : ℕ) (hp : p.Prime) : p.primeFactors = {p} := by
  simpa using Nat.primeFactors_prime_pow (k := 1) (by norm_num) hp

theorem two_step_deriv_of_excess_prime_successor (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hS : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
    (hprime : Nat.Prime (∑ p ∈ M.primeFactors, M / p)) :
    (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors,
        (∑ p ∈ M.primeFactors, M / p) / q) = 1 := by
  set N := ∑ p ∈ M.primeFactors, M / p with hN
  have hp : N.Prime := hprime
  have hpf : N.primeFactors = {N} := pf_prime N hp
  rw [hpf, Finset.sum_singleton]
  exact Nat.div_self (by have := hp.two_le; omega)
