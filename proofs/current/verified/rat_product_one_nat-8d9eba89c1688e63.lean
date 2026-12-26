import Mathlib

theorem rat_product_one_nat (a b c d : ℕ) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : (a : ℚ) / b * ((c : ℚ) / d) = 1) : a * c = b * d := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have h1 : ((a : ℚ) * c) / ((b : ℚ) * d) = 1 := by
    rw [div_mul_div_comm] at h
    exact h
  have h2 : (a : ℚ) * c = (b : ℚ) * d :=
    (div_eq_one_iff_eq (mul_ne_zero hbq hdq)).1 h1
  exact_mod_cast h2
