import Mathlib

theorem sqfree_770q_at_q13 : Squarefree (719 * 13 + 770) := by
  have h : (719 : ℕ) * 13 + 770 = 67 * 151 := by norm_num
  rw [h, Nat.squarefree_mul (by norm_num)]
  exact ⟨Prime.squarefree (Nat.prime_iff.mp (by norm_num)),
    Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩
