import Mathlib

theorem card_sieve_contradiction_form (p c : ℕ) (hp : 1 ≤ p) (hc : 1 ≤ c) :
    c * (30 * p) ≤ 30 * p * (c - 1) → False := by
  intro h
  have hc' : c - 1 < c := by omega
  have hpos : 0 < 30 * p := by omega
  have hlt : 30 * p * (c - 1) < 30 * p * c := Nat.mul_lt_mul_of_pos_left hc' hpos
  have heq : 30 * p * c = c * (30 * p) := by ring
  rw [heq] at hlt
  exact absurd h (Nat.not_le.mpr hlt)