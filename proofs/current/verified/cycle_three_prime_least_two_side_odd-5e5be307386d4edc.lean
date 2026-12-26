theorem cycle_three_prime_least_two_side_odd (N q1 q2 : ℕ) (hq1 : Nat.Prime q1)
    (hq2 : Nat.Prime q2) (hne : q1 ≠ q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hNfac : N = 2 * q1 * q2) :
    Odd (∑ q ∈ N.primeFactors, N / q) := by
  have h2 : Nat.Prime 2 := by norm_num
  have hq1ne2 : q1 ≠ 2 := by
    intro h
    rw [h] at hodd1
    exact (by decide : ¬ Odd 2) hodd1
  have hq2ne2 : q2 ≠ 2 := by
    intro h
    rw [h] at hodd2
    exact (by decide : ¬ Odd 2) hodd2
  have h2pf : (2 : ℕ).primeFactors = ({2} : Finset ℕ) := by
    simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) h2)
  have hq1pf : q1.primeFactors = ({q1} : Finset ℕ) := by
    simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq1)
  have hq2pf : q2.primeFactors = ({q2} : Finset ℕ) := by
    simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq2)
  have hfac : N.primeFactors = ({2, q1, q2} : Finset ℕ) := by
    rw [hNfac, Nat.primeFactors_mul (Nat.mul_ne_zero h2.ne_zero hq1.ne_zero) hq2.ne_zero,
      Nat.primeFactors_mul h2.ne_zero hq1.ne_zero, h2pf, hq1pf, hq2pf]
    ext q
    simp [hq1ne2, hq2ne2, hne]
  have hdiv1 : N / 2 = q1 * q2 := by
    rw [hNfac]
    have h : 2 * (q1 * q2) = 2 * q1 * q2 := by ring
    rw [← h]
    exact Nat.mul_div_cancel_left (q1 * q2) h2.pos
  have hdiv2 : N / q1 = 2 * q2 := by
    rw [hNfac]
    have h : q1 * (2 * q2) = 2 * q1 * q2 := by ring
    rw [← h]
    exact Nat.mul_div_cancel_left (2 * q2) hq1.pos
  have hdiv3 : N / q2 = 2 * q1 := by
    rw [hNfac]
    have h : q2 * (2 * q1) = 2 * q1 * q2 := by ring
    rw [← h]
    exact Nat.mul_div_cancel_left (2 * q1) hq2.pos
  have hnot1 : (2 : ℕ) ∉ ({q1, q2} : Finset ℕ) := by
    simp [Ne.symm hq1ne2, Ne.symm hq2ne2]
  have hnot2 : q1 ∉ ({q2} : Finset ℕ) := by
    simp [hne]
  have hsum : (∑ q ∈ N.primeFactors, N / q) = q1 * q2 + (2 * q2 + 2 * q1) := by
    rw [hfac]
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton,
      hdiv1, hdiv2, hdiv3]
  rw [hsum]
  obtain ⟨a, ha⟩ := hodd1
  obtain ⟨b, hb⟩ := hodd2
  refine ⟨2 * a * b + a + b + q1 + q2, ?_⟩
  rw [ha, hb]
  ring
