theorem three_prime_q1_dvd_Nq1_iff (M N q1 q2 q3 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3) (hne12 : q1 ≠ q2) (hne13 : q1 ≠ q3) (hne23 : q2 ≠ q3) (hNfac : N = q1 * q2 * q3) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : q1 ∣ M ↔ q1 ∣ N / q1 := by
  have hq1pf : q1.primeFactors = ({q1} : Finset ℕ) := by
    simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq1)
  have hq2pf : q2.primeFactors = ({q2} : Finset ℕ) := by
    simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq2)
  have hq3pf : q3.primeFactors = ({q3} : Finset ℕ) := by
    simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq3)
  have h12 : q1 * q2 ≠ 0 := Nat.mul_ne_zero hq1.ne_zero hq2.ne_zero
  have hfac : N.primeFactors = ({q1, q2, q3} : Finset ℕ) := by
    rw [hNfac]
    rw [Nat.primeFactors_mul h12 hq3.ne_zero, Nat.primeFactors_mul hq1.ne_zero hq2.ne_zero, hq1pf, hq2pf, hq3pf]
    ext q
    simp [hne12, hne13, hne23]
  have hsum : (∑ q ∈ N.primeFactors, N / q) = N / q1 + (N / q2 + N / q3) := by
    rw [hfac]
    simp [Finset.sum_insert, hne12, hne13, hne23]
  have hdiv1 : N / q1 = q2 * q3 := by
    rw [hNfac]
    have h : q1 * (q2 * q3) = q1 * q2 * q3 := by ring
    rw [← h]
    exact Nat.mul_div_cancel_left (q2 * q3) hq1.pos
  have hdiv2 : N / q2 = q1 * q3 := by
    rw [hNfac]
    have h : q2 * (q1 * q3) = q1 * q2 * q3 := by ring
    rw [← h]
    exact Nat.mul_div_cancel_left (q1 * q3) hq2.pos
  have hdiv3 : N / q3 = q1 * q2 := by
    rw [hNfac]
    have h : q3 * (q1 * q2) = q1 * q2 * q3 := by ring
    rw [← h]
    exact Nat.mul_div_cancel_left (q1 * q2) hq3.pos
  have hM : M = (q1 * q2 + q1 * q3) + q2 * q3 := by
    rw [← hNM, hsum, hdiv1, hdiv2, hdiv3]
    ring
  rw [hM, hdiv1]
  have h1 : q1 ∣ (q1 * q2 + q1 * q3) := dvd_add (dvd_mul_right q1 q2) (dvd_mul_right q1 q3)
  exact (Nat.dvd_add_iff_right h1).symm
