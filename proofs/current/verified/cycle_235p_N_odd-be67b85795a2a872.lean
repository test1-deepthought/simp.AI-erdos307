import Mathlib

theorem cycle_235p_N_odd (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hN : N = 31 * p + 30) :
    Odd N := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  rw [hN]
  have h1 : Odd (31 * p) := by
    have h := hpodd.mul (by norm_num : Odd 31)
    rwa [Nat.mul_comm p 31] at h
  exact h1.add_even (by norm_num : Even 30)
