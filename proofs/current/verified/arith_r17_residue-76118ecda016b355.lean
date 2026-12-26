theorem arith_r17_residue : ∀ p : ℕ, (289 : ℕ) ∣ 479 * p + 259 → p % 289 = 61 := by
  intro p h
  have hp : (479 * p + 259) % 289 = 0 := Nat.mod_eq_zero_of_dvd h
  omega
