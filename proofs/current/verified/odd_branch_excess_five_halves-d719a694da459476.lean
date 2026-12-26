import Mathlib

/-! ## Strengthened excess bound in the odd two-element branch

If `q1, q2` are distinct odd primes with `q1 + q2 = 2m` and
`q1*q2 = m + 2*D(m)`, then `(q1 - 3)*(q2 - 3) >= 0` gives
`q1*q2 + 9 >= 3*q1 + 3*q2 = 6*m`, so `5*m - 9 <= 2*D(m)`, i.e.
`S(m) >= 5/2 - 9/(2m)`. -/

theorem odd_branch_excess_five_halves (m q1 q2 : ℕ) (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : 5 * m ≤ 2 * (∑ r ∈ m.primeFactors, m / r) + 9 := by
  have hq13 : 3 ≤ q1 := by
    have h2 := hq1.two_le
    have hne2 : q1 ≠ 2 := by
      intro h
      rw [h] at hodd1
      obtain ⟨k, hk⟩ := hodd1
      omega
    omega
  have hq23 : 3 ≤ q2 := by
    have h2 := hq2.two_le
    have hne2 : q2 ≠ 2 := by
      intro h
      rw [h] at hodd2
      obtain ⟨k, hk⟩ := hodd2
      omega
    omega
  have hmain : 6 * m ≤ q1 * q2 + 9 := by
    have hZ : (6 * (m : ℤ)) ≤ (q1 : ℤ) * (q2 : ℤ) + 9 := by
      have h1 : (3 : ℤ) ≤ (q1 : ℤ) := by exact_mod_cast hq13
      have h2 : (3 : ℤ) ≤ (q2 : ℤ) := by exact_mod_cast hq23
      have hsum : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hMfac
      have hfac : (0 : ℤ) ≤ ((q1 : ℤ) - 3) * ((q2 : ℤ) - 3) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [hfac, hsum]
    exact_mod_cast hZ
  omega
