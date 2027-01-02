import Mathlib

theorem odd_branch_card_upper_from_window (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    (6 * m * m) ^ (m.primeFactors.card) ≥ m ∧ q1 * q2 < m ^ 2 := by
  constructor
  · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hpmem : p ∈ m.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hp, hpdvd, by omega⟩
    have hcard : 1 ≤ m.primeFactors.card := Finset.card_pos.mpr ⟨p, hpmem⟩
    have hbase : (1 : ℕ) ≤ 6 * m * m := by nlinarith
    have hle := pow_le_pow_right₀ hbase hcard
    simp only [pow_one] at hle
    nlinarith
  · have key : ∀ a b : ℕ, a ≠ b → 4 * (a : ℚ) * b < ((a : ℚ) + b) ^ 2 := by
      intro a b hab
      rcases lt_or_gt_of_ne hab with h | h
      · have h1 : a + 1 ≤ b := h
        have h2 : (a : ℚ) + 1 ≤ b := by exact_mod_cast h1
        nlinarith
      · have h1 : b + 1 ≤ a := h
        have h2 : (b : ℚ) + 1 ≤ a := by exact_mod_cast h1
        nlinarith
    have hq : 4 * (q1 : ℚ) * q2 < ((q1 : ℚ) + q2) ^ 2 := key q1 q2 hne
    have hsumq : (q1 : ℚ) + q2 = 2 * m := by exact_mod_cast hMfac
    rw [hsumq] at hq
    have hq' : (q1 : ℚ) * q2 < (m : ℚ) ^ 2 := by nlinarith
    exact_mod_cast hq'
