import Mathlib

theorem weighted_defect_identity (N a : ℕ) :
    (∑ q ∈ N.primeFactors, ((q : ℤ) - (a : ℤ)) * ((N / q : ℕ) : ℤ))
      = (N.primeFactors.card : ℤ) * (N : ℤ)
        - (a : ℤ) * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) := by
  have h1 : ∀ q ∈ N.primeFactors,
      ((q : ℤ) - (a : ℤ)) * ((N / q : ℕ) : ℤ)
        = (q : ℤ) * ((N / q : ℕ) : ℤ) - (a : ℤ) * ((N / q : ℕ) : ℤ) := by
    intro q hq; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  have h2 : ∀ q ∈ N.primeFactors, (q : ℤ) * ((N / q : ℕ) : ℤ) = (N : ℤ) := by
    intro q hq
    have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [Finset.sum_congr rfl h2, Finset.sum_const]
  simp

theorem defect_nonneg (N r : ℕ) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (r : ℤ) * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ))
      ≤ (N.primeFactors.card : ℤ) * (N : ℤ) := by
  have hnonneg : 0 ≤ ∑ q ∈ N.primeFactors, ((q : ℤ) - (r : ℤ)) * ((N / q : ℕ) : ℤ) := by
    apply Finset.sum_nonneg
    intro q hq
    have h1 : (r : ℤ) ≤ (q : ℤ) := by exact_mod_cast hrmin q hq
    have h2 : (0 : ℤ) ≤ ((N / q : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le (N / q)
    exact mul_nonneg (by linarith) h2
  have hid := weighted_defect_identity N r
  linarith

theorem cycle_defect_least_prime_coprime_form (M N r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hr : r ∈ N.primeFactors)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (r : ℤ) * (M : ℤ) ≤ (N.primeFactors.card : ℤ) * (N : ℤ) := by
  have h := defect_nonneg N r hrmin
  have hcast : (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) = (M : ℤ) := by
    rw [← hNM]; push_cast; rfl
  rw [hcast] at h
  exact h
