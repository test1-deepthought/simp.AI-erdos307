
import Mathlib

theorem not_three_prime_deriv_lt_prod_aux :
    ¬ (∀ q1 q2 q3 : ℕ, 2 ≤ q1 → 3 ≤ q2 → 5 ≤ q3 → q1 < q2 → q2 < q3 →
        q1 * q2 + q1 * q3 + q2 * q3 < q1 * q2 * q3) := by
  intro h
  have h1 := h 2 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1
