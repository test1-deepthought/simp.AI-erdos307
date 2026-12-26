theorem odd_branch_excess_implies_D_gt_m (m q1 q2 : ℕ) (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) :
    m < ∑ s ∈ m.primeFactors, m / s := by
  by_contra hle
  have hDle : (∑ s ∈ m.primeFactors, m / s) ≤ m := le_of_not_gt hle
  have hq1ge3 : 3 ≤ q1 := by
    obtain ⟨k, hk⟩ := hodd1
    have hq1two : 2 ≤ q1 := hq1.two_le
    omega
  have hq2ge3 : 3 ≤ q2 := by
    obtain ⟨k, hk⟩ := hodd2
    have hq2two : 2 ≤ q2 := hq2.two_le
    omega
  have hlowZ : (6 * (m : ℤ) - 9) ≤ (q1 : ℤ) * (q2 : ℤ) := by
    have hq1Z : (3 : ℤ) ≤ q1 := by exact_mod_cast hq1ge3
    have hq2Z : (3 : ℤ) ≤ q2 := by exact_mod_cast hq2ge3
    have hsumZ : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hMfac
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (q1 : ℤ) - 3 by omega)
      (show (0 : ℤ) ≤ (q2 : ℤ) - 3 by omega)]
  have hupper : q1 * q2 ≤ 3 * m := by omega
  have hupperZ : (q1 : ℤ) * (q2 : ℤ) ≤ 3 * (m : ℤ) := by exact_mod_cast hupper
  have hmle3Z : (m : ℤ) ≤ 3 := by nlinarith [hlowZ, hupperZ]
  have hmle3 : m ≤ 3 := by exact_mod_cast hmle3Z
  interval_cases m
  · omega
  · have hD3 : (∑ s ∈ (3 : ℕ).primeFactors, 3 / s) = 1 := by norm_num
    rw [hD3] at hsplit
    omega
