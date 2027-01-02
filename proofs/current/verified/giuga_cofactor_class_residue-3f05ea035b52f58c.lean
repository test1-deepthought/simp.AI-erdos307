theorem giuga_cofactor_class_residue (M p : ℕ) (hp2 : p % 2 = 1)
  (h : ((M / p + 4) / p) % 16 = if p % 8 = 3 ∨ p % 8 = 5 then (M + 4 * p + 8) % 16 else (M + 4 * p) % 16) :
  ((M / p + 4) / p) % 16 = if p % 8 = 1 ∨ p % 8 = 3 then (M + 4) % 16 else (M + 12) % 16 := by
  rw [h]
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h8 with h1 | h3 | h5 | h7
  · rw [h1]; simp; omega
  · rw [h3]; simp; omega
  · rw [h5]; simp; omega
  · rw [h7]; simp; omega
