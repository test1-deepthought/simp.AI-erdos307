import Mathlib

theorem odd_branch_quad_identity (m q1 q2 : ℕ) (hsum : q1 + q2 = 2 * m) (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) : q1 ^ 2 + 2 * (∑ s ∈ m.primeFactors, m / s) = m * (2 * q1 - 1) := by
  by_cases hq0 : q1 = 0
  · subst hq0
    have hq2 : q2 = 2 * m := by omega
    have hm : m + 2 * (∑ s ∈ m.primeFactors, m / s) = 0 := by
      rw [← hprod, hq2]
      simp
    have hm0 : m = 0 := by omega
    subst hm0
    simp
  · have hqpos : 1 ≤ q1 := by omega
    have hq2 : (q2 : ℤ) = 2 * (m : ℤ) - (q1 : ℤ) := by
      have h := congrArg (fun x : ℕ => (x : ℤ)) hsum
      omega
    have hprodZ : (q1 : ℤ) * (q2 : ℤ) = (m : ℤ) + 2 * ((∑ s ∈ m.primeFactors, m / s : ℕ) : ℤ) := by
      exact_mod_cast hprod
    have htargetZ : (q1 : ℤ) ^ 2 + 2 * ((∑ s ∈ m.primeFactors, m / s : ℕ) : ℤ) = (m : ℤ) * (2 * (q1 : ℤ) - 1) := by
      nlinarith
    have hsub : ((2 * q1 - 1 : ℕ) : ℤ) = 2 * (q1 : ℤ) - 1 := by
      have : 1 ≤ 2 * q1 := by omega
      omega
    rw [← hsub] at htargetZ
    exact_mod_cast htargetZ