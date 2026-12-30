import Mathlib

theorem odd_branch_q1_eq_three_D_mod9 (m q1 q2 : ℕ)
    (hm : 2 ≤ m)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) :
    (∑ r ∈ m.primeFactors, m / r) % 9 = (7 * m) % 9 := by
  let D : ℕ := ∑ r ∈ m.primeFactors, m / r
  have h2 : 2 * D + 9 = 5 * m := by
    have h : 3 * q2 = m + 2 * D := by simpa [hq1eq, D] using hsplit
    rw [hq1eq] at hMfac
    omega
  have hDcast : (2 : ZMod 9) * ((D : ℕ) : ZMod 9) = 5 * (m : ZMod 9) := by
    have hcast : (((2 * D + 9 : ℕ)) : ZMod 9) = (((5 * m : ℕ)) : ZMod 9) := by
      exact congrArg (fun x : ℕ => (x : ZMod 9)) h2
    have h9 : (9 : ZMod 9) = 0 := by decide
    push_cast at hcast
    rw [h9] at hcast
    simpa using hcast
  have hmul := congrArg (fun x : ZMod 9 => x * 5) hDcast
  have hL : ((2 : ZMod 9) * ((D : ℕ) : ZMod 9)) * 5 = ((D : ℕ) : ZMod 9) := by
    have e : (2 : ZMod 9) * ((D : ℕ) : ZMod 9) * 5 = ((D : ℕ) : ZMod 9) * (2 * 5) := by ring
    rw [e]
    have h25 : (2 * 5 : ZMod 9) = 1 := by
      have e2 : (2 * 5 : ZMod 9) = ((10 : ℕ) : ZMod 9) := by push_cast; ring
      rw [e2]
      exact (ZMod.natCast_eq_natCast_iff 10 1 9).mpr (by decide)
    rw [h25]; ring
  have hR : (5 * (m : ZMod 9)) * 5 = (7 : ZMod 9) * (m : ZMod 9) := by
    have e : (5 * (m : ZMod 9)) * 5 = ((25 : ℕ) : ZMod 9) * (m : ZMod 9) := by push_cast; ring
    rw [e]
    have h25 : ((25 : ℕ) : ZMod 9) = ((7 : ℕ) : ZMod 9) :=
      (ZMod.natCast_eq_natCast_iff 25 7 9).mpr (by decide)
    rw [h25]; ring
  have hD7 : ((D : ℕ) : ZMod 9) = (7 : ZMod 9) * (m : ZMod 9) := by
    rw [hL, hR] at hmul
    exact hmul
  have hZ3 : ((D : ℕ) : ZMod 9) = ((7 * m : ℕ) : ZMod 9) := by
    rw [hD7]; push_cast; ring
  have hMe := (ZMod.natCast_eq_natCast_iff D (7 * m) 9).mp hZ3
  exact hMe
