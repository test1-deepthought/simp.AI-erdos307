import Mathlib

-- simp.AI include begin: primeFactors_210 sha256=64126a7896c60de57a46e29f93cbfc1dce24afae78870ac7ee54bb3a4c7a1973
theorem primeFactors_210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
  rw [← Nat.toFinset_factors]
  simp
-- simp.AI include end: primeFactors_210

-- simp.AI include begin: primeFactors_247 sha256=f5be5250b46b57d68aee6d4d534b52c85004f55c8b47e04a84850c721bd284af
theorem primeFactors_247 : (247 : ℕ).primeFactors = {13, 19} := by
  rw [← Nat.toFinset_factors]
  simp
-- simp.AI include end: primeFactors_247

theorem not_cycle_of_excess_side_210 (N : ℕ) (hN : 2 ≤ N) (hcop : Nat.Coprime 210 N)
    (hsqN : Squarefree N)
    (hMN : (∑ p ∈ (210 : ℕ).primeFactors, 210 / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = 210) : False := by
  have hD : (∑ p ∈ (210 : ℕ).primeFactors, 210 / p) = 247 := by
    rw [primeFactors_210]
    norm_num
  have hN247 : N = 247 := by rw [← hMN, hD]
  subst hN247
  have hD2 : (∑ q ∈ (247 : ℕ).primeFactors, 247 / q) = 32 := by
    rw [primeFactors_247]
    norm_num
  rw [hD2] at hNM
  norm_num at hNM
