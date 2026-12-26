theorem arith_r17_residue_sq : ∀ p : ℕ, (289 : ℕ) ∣ 961 * p + 16230 → p % 289 = 61 := by
  intro p h
  have hp : (961 * p + 16230) % 289 = 0 := Nat.mod_eq_zero_of_dvd h
  omega
