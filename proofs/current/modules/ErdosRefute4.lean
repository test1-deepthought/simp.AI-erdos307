import Mathlib

def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

theorem pf_prime (p : ℕ) (hp : p.Prime) : p.primeFactors = {p} := by
  simpa using Nat.primeFactors_prime_pow (k := 1) (by norm_num) hp

theorem two_step_prime_successor_lt (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hS : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
    (hprime : Nat.Prime (∑ p ∈ M.primeFactors, M / p)) :
    (∑ q ∈ (∑ p ∈ M.primeFactors, M / p).primeFactors,
        (∑ p ∈ M.primeFactors, M / p) / q) < M := by
  set N := ∑ p ∈ M.primeFactors, M / p with hN
  have hp : N.Prime := hprime
  have hpf : N.primeFactors = {N} := pf_prime N hp
  rw [hpf, Finset.sum_singleton, Nat.div_self (by have := hp.two_le; omega)]
  omega
