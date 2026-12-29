
theorem cycle_235p_cofactor_congruence (r N : ℕ) (hrpos : 0 < r) (hrN : r ∣ N)
    (hsq : r ^ 2 ∣ 31 * N + 900 * r) :
    r ∣ 31 * (N / r) + 900 := by
  set m := N / r with hm
  have hNm : N = r * m := by
    rw [hm]; exact (Nat.mul_div_cancel' hrN).symm
  have hrw : 31 * N + 900 * r = r * (31 * m + 900) := by
    rw [hNm]; ring
  have hsq' : r * r ∣ r * (31 * m + 900) := by
    rw [← hrw]; simpa [sq] using hsq
  exact Nat.dvd_of_mul_dvd_mul_left hrpos hsq'
