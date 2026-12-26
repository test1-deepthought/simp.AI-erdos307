import Mathlib

theorem odd_branch_m_odd (m q1 q2 : ℕ) (hodd1 : Odd q1) (hodd2 : Odd q2) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : Odd m := by
  have hoddprod : Odd (q1 * q2) := hodd1.mul hodd2
  by_contra h
  have heven : Even m := Nat.not_odd_iff_even.mp h
  obtain ⟨a, ha⟩ := heven
  obtain ⟨c, hc⟩ := hoddprod
  omega
