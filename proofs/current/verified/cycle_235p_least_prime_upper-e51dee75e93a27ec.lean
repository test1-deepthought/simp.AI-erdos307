import Mathlib

theorem weighted_defect_identity2 (N a : ℕ) :
    (∑ q ∈ N.primeFactors, ((q : ℤ) - (a : ℤ)) * ((N / q : ℕ) : ℤ))
      = (N.primeFactors.card : ℤ) * (N : ℤ)
        - (a : ℤ) * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) := by
  have h1 : ∀ q ∈ N.primeFactors,
      ((q : ℤ) - (a : ℤ)) * ((N / q : ℕ) : ℤ)
        = (q : ℤ) * ((N / q : ℕ) : ℤ) - (a : ℤ) * ((N / q : ℕ) : ℤ) := by
    intro q hq
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  have h2 : ∀ q ∈ N.primeFactors, (q : ℤ) * ((N / q : ℕ) : ℤ) = (N : ℤ) := by
    intro q hq
    have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [Finset.sum_congr rfl h2, Finset.sum_const]
  simp

theorem defect_nonneg2 (N r : ℕ) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (r : ℤ) * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ))
      ≤ (N.primeFactors.card : ℤ) * (N : ℤ) := by
  have hnonneg : 0 ≤ ∑ q ∈ N.primeFactors, ((q : ℤ) - (r : ℤ)) * ((N / q : ℕ) : ℤ) := by
    apply Finset.sum_nonneg
    intro q hq
    have h1 : (r : ℤ) ≤ (q : ℤ) := by exact_mod_cast hrmin q hq
    have h2 : (0 : ℤ) ≤ ((N / q : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le (N / q)
    exact mul_nonneg (by linarith) h2
  have hid := weighted_defect_identity2 N r
  linarith

theorem cycle_235p_least_prime_upper (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) (hr : r ∈ N.primeFactors)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hcard : N.primeFactors.card = 16) :
    r ≤ 34 := by
  have h := defect_nonneg2 N r hrmin
  have hcast : (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) = ((30 * p : ℕ) : ℤ) := by
    rw [← hderiv]
    push_cast
    rfl
  rw [hcast] at h
  have h1 : (r : ℤ) * (30 * (p : ℤ)) ≤ 16 * (31 * (p : ℤ) + 30) := by
    refine le_trans h ?_
    rw [hcard, hN]
    push_cast
    norm_num
  have hp7' : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp7
  have h2 : (0 : ℤ) < (p : ℤ) := by linarith
  nlinarith [h1, h2, hp7']
