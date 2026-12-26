theorem odd_branch_no_square_case (q1 q2 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (h : q1 * q1 * q2 = q2 * (q1 + q2)) : False := by
  have hq2pos : 0 < q2 := hq2.pos
  have hmul : q2 * (q1 * q1) = q2 * (q1 + q2) := by
    rw [← h]
    exact Nat.mul_comm q2 (q1 * q1) ▸ rfl
  have hEq : q1 * q1 = q1 + q2 := Nat.eq_of_mul_eq_mul_left hq2pos hmul
  have hq1dvd : q1 ∣ q1 + q2 := by
    rw [← hEq]
    exact dvd_mul_right q1 q1
  have hdvd : q1 ∣ q2 := (Nat.dvd_add_right (dvd_refl q1)).mp hq1dvd
  have heq : q1 = q2 := (Nat.prime_dvd_prime_iff_eq hq1 hq2).mp hdvd
  rw [← heq] at hEq
  have h2' : q1 * q1 = q1 * 2 := by omega
  have h2 : q1 = 2 := Nat.eq_of_mul_eq_mul_left hq1.pos h2'
  obtain ⟨k, hk⟩ := hodd1
  omega
