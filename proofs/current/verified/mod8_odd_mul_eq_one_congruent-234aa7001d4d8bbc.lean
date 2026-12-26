import Mathlib

theorem mod8_odd_mul_eq_one_congruent (A B : ℕ) (h : Nat.ModEq 8 (A * B) 1)
    (ha : Odd A) (hb : Odd B) : Nat.ModEq 8 A B := by
  have h1 : (A * B) % 8 = 1 := by
    have h' : (A * B) % 8 = 1 % 8 := h
    simpa using h'
  have h2 : ((A % 8) * (B % 8)) % 8 = 1 := by
    rw [Nat.mul_mod] at h1; exact h1
  have hA : A % 2 = 1 := Nat.odd_iff.mp ha
  have hB : B % 2 = 1 := Nat.odd_iff.mp hb
  have hA8 : A % 8 = 1 ∨ A % 8 = 3 ∨ A % 8 = 5 ∨ A % 8 = 7 := by omega
  have hB8 : B % 8 = 1 ∨ B % 8 = 3 ∨ B % 8 = 5 ∨ B % 8 = 7 := by omega
  change A % 8 = B % 8
  rcases hA8 with hA' | hA' | hA' | hA' <;>
    rcases hB8 with hB' | hB' | hB' | hB' <;>
    (simp only [hA', hB'] at h2 ⊢ <;> omega)
