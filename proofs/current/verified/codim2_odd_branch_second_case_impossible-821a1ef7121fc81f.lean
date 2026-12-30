theorem codim2_odd_branch_second_case_impossible (M N q1 q2 : ℕ)
    (hM : M = q1 + q2) (hN : N = q1 * q2)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hlt : q1 < q2) :
    ¬ (q1 * q1 * q2 = q2 * M) := by
  intro h
  subst hM
  have hq2pos : 0 < q2 := hq2.pos
  have hL : q1 * q1 * q2 = q2 * (q1 * q1) := Nat.mul_comm (q1 * q1) q2
  rw [hL] at h
  have hc : q1 * q1 = q1 + q2 := Nat.eq_of_mul_eq_mul_left hq2pos h
  have hsub : q2 = q1 * q1 - q1 := by
    rw [hc, Nat.add_comm q1 q2, Nat.add_sub_cancel]
  have hq2eq : q2 = q1 * (q1 - 1) := by
    rw [hsub, Nat.mul_sub_left_distrib]
    simp
  have hdvd : q1 ∣ q2 := ⟨q1 - 1, hq2eq⟩
  have heq : q1 = q2 := (Nat.prime_dvd_prime_iff_eq hq1 hq2).mp hdvd
  omega
