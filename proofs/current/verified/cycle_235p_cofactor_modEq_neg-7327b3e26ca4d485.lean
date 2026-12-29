theorem cycle_235p_cofactor_modEq_neg (r m : ℕ) (h : r ∣ 31 * m + 900) :
    (31 : ZMod r) * (m : ZMod r) = -900 := by
  have hz : ((31 * m + 900 : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff (31 * m + 900) r).2 h
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz
