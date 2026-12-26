import Mathlib

-- 719 * 13 + 770 = 10117 = 67 * 151 with 67, 151 distinct primes, so 10117 is squarefree.
-- This refutes the registered goal not_cycle_770q_at_q13 : ¬ Squarefree (719 * 13 + 770).
theorem not_not_sqfree_770q_at_q13 : ¬¬ Squarefree (719 * 13 + 770) := by
  intro h
  have e : (719 * 13 + 770 : ℕ) = 67 * 151 := by norm_num
  have h67 : Nat.Prime 67 := by norm_num
  have h151 : Nat.Prime 151 := by norm_num
  have hs : Squarefree (719 * 13 + 770) := by
    rw [e, Nat.squarefree_mul (by norm_num)]
    exact ⟨h67.squarefree, h151.squarefree⟩
  exact h hs
