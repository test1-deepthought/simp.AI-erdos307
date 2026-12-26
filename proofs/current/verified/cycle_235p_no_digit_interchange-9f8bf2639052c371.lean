import Mathlib

theorem floor_pow_no_match_large : ∀ p : ℕ, 200 ≤ p → p * p / 1000 ≠ p / 10 := by
  intro p hp h
  have hdiv := Nat.div_add_mod (p * p) 1000
  have hdiv2 := Nat.div_add_mod p 10
  have hmod : (p * p) % 1000 < 1000 := Nat.mod_lt _ (by norm_num)
  have hmod2 : p % 10 < 10 := Nat.mod_lt p (by norm_num)
  rw [h] at hdiv
  have hle : 1000 * (p / 10) ≤ p * p := by omega
  have hlt : p * p < 1000 * (p / 10 + 1) := by omega
  have hge : 10 * (p / 10) ≤ p := by omega
  have h1 : 100 * (p / 10) * (p / 10) ≤ p * p := by nlinarith
  have h2 : 100 * (p / 10) * (p / 10) < 1000 * (p / 10 + 1) := by nlinarith
  have hq : p / 10 ≤ 11 := by
    by_contra hc
    have hc' : 12 ≤ p / 10 := by omega
    nlinarith
  omega

theorem cycle_235p_no_digit_interchange (p : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hfloor : 1072030018374 ≤ p) : p * p / 1000 ≠ p / 10 := by
  intro h
  exact floor_pow_no_match_large p (by omega) h
