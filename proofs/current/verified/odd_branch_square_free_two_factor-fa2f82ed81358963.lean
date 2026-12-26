import Mathlib

theorem odd_branch_square_free_two_factor (M q1 q2 : ℕ) (hq1 : Nat.Prime q1)
    (hq2 : Nat.Prime q2) (hMsq : Squarefree M) (hM : M = q1 + q2)
    (hNM : (∑ p ∈ M.primeFactors, M / p) = q1 * q2)
    (hcard : M.primeFactors.card = 2) : False := by
  obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp hcard
  have hpmem : p ∈ M.primeFactors := by rw [hset]; simp
  have hqmem : q ∈ M.primeFactors := by rw [hset]; simp
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpmem
  have hq : Nat.Prime q := Nat.prime_of_mem_primeFactors hqmem
  have hprod : M = p * q := by
    have h1 : ∏ r ∈ M.primeFactors, r = M := Nat.prod_primeFactors_of_squarefree hMsq
    rw [hset, Finset.prod_pair hpq] at h1
    exact h1.symm
  have hsum : M / p + M / q = q1 * q2 := by
    have h1 := hNM
    rw [hset, Finset.sum_pair hpq] at h1
    exact h1
  have hMp : M / p = q := by
    rw [hprod]; exact Nat.mul_div_cancel_left q hp.pos
  have hMq : M / q = p := by
    rw [hprod, Nat.mul_comm]; exact Nat.mul_div_cancel_left p hq.pos
  have hsum' : p + q = q1 * q2 := by
    have h1 := hsum
    rw [hMp, hMq] at h1
    rw [Nat.add_comm] at h1
    exact h1
  have hMpq : p * q = q1 + q2 := by rw [← hprod, hM]
  have A : (p : ℤ) * q = q1 + q2 := by exact_mod_cast hMpq
  have B : (p : ℤ) + q = q1 * q2 := by exact_mod_cast hsum'
  have hpge : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hqge : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
  have hq1ge : (2 : ℤ) ≤ (q1 : ℤ) := by exact_mod_cast hq1.two_le
  have hq2ge : (2 : ℤ) ≤ (q2 : ℤ) := by exact_mod_cast hq2.two_le
  have s1 : (1 : ℤ) ≤ ((q1 : ℤ) - 1) * ((q2 : ℤ) - 1) := by nlinarith
  have s2 : (1 : ℤ) ≤ ((p : ℤ) - 1) * ((q : ℤ) - 1) := by nlinarith
  have key : (p : ℤ) * q = p + q := by nlinarith [A, B, s1, s2]
  have e : ((p : ℤ) - 1) * ((q : ℤ) - 1) = 1 := by nlinarith [key]
  have k : (0 : ℤ) ≤ ((p : ℤ) - 1) * ((q : ℤ) - 2) := by
    apply mul_nonneg <;> linarith
  have hple : (p : ℤ) ≤ 2 := by nlinarith [e, k]
  have k2 : (0 : ℤ) ≤ ((q : ℤ) - 1) * ((p : ℤ) - 2) := by
    apply mul_nonneg <;> linarith
  have hqle : (q : ℤ) ≤ 2 := by nlinarith [e, k2]
  have hpv : p = 2 := by omega
  have hqv : q = 2 := by omega
  omega
