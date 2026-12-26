import Mathlib

lemma coprime_eight_of_odd (m : ℕ) (hm : Odd m) : Nat.Coprime m 8 := by
  have h2 : Nat.Coprime m 2 := by
    rw [Nat.coprime_comm]
    exact Nat.coprime_two_left.mpr hm
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  rw [h8]
  exact Nat.Coprime.pow_right 3 h2