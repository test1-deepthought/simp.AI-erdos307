import Mathlib

theorem odd_branch_disc_square (m q1 q2 D : ℕ) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * D) (hle : q1 ≤ q2) :
    ∃ s : ℤ, (m : ℤ) ^ 2 - (m : ℤ) - 2 * (D : ℤ) = s ^ 2 := by
  have h1 : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hMfac
  have h2 : (q1 : ℤ) * (q2 : ℤ) = (m : ℤ) + 2 * (D : ℤ) := by exact_mod_cast hsplit
  refine ⟨(m : ℤ) - (q1 : ℤ), ?_⟩
  nlinarith [h1, h2]
