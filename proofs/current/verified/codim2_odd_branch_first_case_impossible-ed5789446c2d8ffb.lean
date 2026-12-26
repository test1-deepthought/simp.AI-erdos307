theorem codim2_odd_branch_first_case_impossible (M N q1 q2 : ℕ) (hM2 : 2 ≤ M)
    (hN2 : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hM : M = q1 + q2) (hN : N = q1 * q2)
    (hNM : (∑ q ∈ M.primeFactors, M / q) = N)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hcard : N.primeFactors.card = 2) (hlt : q1 < q2) :
    ¬ (q1 * q1 * q2 = q1 * M + q1 * q2 / q2 + (N / q1 - N / q2)) := by
  intro h
  subst hM
  subst hN
  have hq1pos : 0 < q1 := hq1.pos
  have hq2pos : 0 < q2 := hq2.pos
  have e1 : q1 * q2 / q2 = q1 := Nat.mul_div_cancel q1 hq2pos
  have e2 : q1 * q2 / q1 = q2 := Nat.mul_div_cancel_left q2 hq1pos
  rw [e1, e2] at h
  have hsum : q1 + (q2 - q1) = q2 := Nat.add_sub_of_le (le_of_lt hlt)
  have hexp : q1 * (q1 + q2) = q1 * q1 + q1 * q2 := Nat.mul_add q1 q1 q2
  have hq : q1 * q1 * q2 = q1 * q1 + q1 * q2 + q2 := by
    calc q1 * q1 * q2 = q1 * (q1 + q2) + q1 + (q2 - q1) := h
      _ = q1 * q1 + q1 * q2 + q1 + (q2 - q1) := by rw [hexp]
      _ = q1 * q1 + q1 * q2 + (q1 + (q2 - q1)) := by rw [Nat.add_assoc]
      _ = q1 * q1 + q1 * q2 + q2 := by rw [hsum]
  have hq1dvd : q1 ∣ q1 * q1 * q2 := ⟨q1 * q2, by rw [Nat.mul_comm q1 q1]; ring⟩
  have hq1dvd2 : q1 ∣ q1 * q1 + q1 * q2 + q2 := by
    rw [← hq]
    exact hq1dvd
  have h1 : q1 ∣ q1 * q1 + q1 * q2 :=
    dvd_add (dvd_mul_right q1 q1) (dvd_mul_right q1 q2)
  have hdvd : q1 ∣ q2 := (Nat.dvd_add_right h1).mp hq1dvd2
  have heq : q1 = q2 := (Nat.prime_dvd_prime_iff_eq hq1 hq2).mp hdvd
  omega
