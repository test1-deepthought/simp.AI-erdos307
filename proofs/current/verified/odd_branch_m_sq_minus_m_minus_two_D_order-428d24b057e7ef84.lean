theorem odd_branch_m_sq_minus_m_minus_two_D_order (m q1 q2 : ℕ) (hMeq : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * ∑ s ∈ m.primeFactors, m / s) (hq1m : q1 ≤ m) :
    m ^ 2 - m - 2 * ∑ s ∈ m.primeFactors, m / s = (m - q1) ^ 2 := by
  set D := ∑ s ∈ m.primeFactors, m / s with hDdef
  have hD : q1 * q2 = m + 2 * D := by simpa [hDdef] using hsplit
  obtain ⟨r, hr⟩ : ∃ r, m = q1 + r := ⟨m - q1, by omega⟩
  have hrq : r = m - q1 := by omega
  have hq2 : q2 = m + r := by omega
  have hq1r : q1 = m - r := by omega
  have hprod : m ^ 2 - r ^ 2 = m + 2 * D := by
    rw [← hD, hq2, hq1r]
    simpa [mul_comm] using Nat.sq_sub_sq m r
  have hrle : r ≤ m := by omega
  have hsquared : r ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hrle 2
  have hsum : m ^ 2 = r ^ 2 + m + 2 * D := by omega
  have hmain : m ^ 2 - m - 2 * D = r ^ 2 := by omega
  rw [← hrq]
  simpa [hDdef] using hmain
