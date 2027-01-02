theorem cycle_recip_balance_identity (p d' T e : ℕ) (hp : 1 ≤ p) (hd' : 1 ≤ d')
    (he : e = d' + p * T) (hepos : 0 < e) :
    (T : ℚ) / (d' : ℚ) + ((p * d' : ℕ) : ℚ) / (e : ℚ)
      = 2 - 1 / (p : ℚ) + ((e : ℚ) - (p : ℚ) * (d' : ℚ)) ^ 2
          / (((p * d' : ℕ) : ℚ) * (e : ℚ)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hd0 : (d' : ℚ) ≠ 0 := by exact_mod_cast (show d' ≠ 0 by omega)
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have h1 : ((p * d' : ℕ) : ℚ) = (p : ℚ) * (d' : ℚ) := by push_cast; ring
  have heq : (e : ℚ) = (d' : ℚ) + (p : ℚ) * (T : ℚ) := by exact_mod_cast he
  rw [heq, h1]
  have hpd : (p : ℚ) * (d' : ℚ) ≠ 0 := mul_ne_zero hp0 hd0
  have hden : (d' : ℚ) + (p : ℚ) * (T : ℚ) ≠ 0 := by
    have h1' : (0 : ℚ) < (d' : ℚ) := by exact_mod_cast (show 0 < d' by omega)
    have h2' : (0 : ℚ) ≤ (T : ℚ) := by exact_mod_cast (show 0 ≤ T by omega)
    have h3' : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
    have : (0 : ℚ) < (d' : ℚ) + (p : ℚ) * (T : ℚ) := by nlinarith
    exact ne_of_gt this
  field_simp
  ring
