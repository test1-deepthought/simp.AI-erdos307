theorem primeCounting'_three_mul_sub_seven_le (j : ℕ) (hj : 6 ≤ j) :
    Nat.primeCounting' (3 * j - 7) ≤ j := by
  by_cases h6 : j = 6
  · rw [h6]; decide
  · have hj7 : 7 ≤ j := by omega
    have hbound : 5 + 2 * ((3 * j - 19) / 6 + 1) ≤ j := by omega
    have hrew : 3 * j - 7 = 12 + (3 * j - 19) := by omega
    rw [hrew]
    have h := Nat.primeCounting'_add_le (a := 6) (k := 12) (by norm_num) (by norm_num) (3 * j - 19)
    have h12 : Nat.primeCounting' 12 = 5 := by decide
    have htot : Nat.totient 6 = 2 := by decide
    rw [h12, htot] at h
    exact le_trans h hbound