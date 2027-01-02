import Mathlib

theorem s1030_mod_ten (s : ℕ) (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s) :
    s % 10 = 3 := by
  have h : 23 * s = 10 * (∑ p ∈ s.primeFactors, s / p) + 9 := hB.symm
  omega
