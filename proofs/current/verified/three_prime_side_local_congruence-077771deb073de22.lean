theorem three_prime_side_local_congruence (M N q1 q2 q3 : ℕ) (hq1 : Nat.Prime q1)
    (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3) (hne12 : q1 ≠ q2) (hne13 : q1 ≠ q3)
    (hne23 : q2 ≠ q3) (hNfac : N = q1 * q2 * q3)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M % q1 = (N / q1) % q1 := by
  have hNM' : (∑ q ∈ (q1 * q2 * q3).primeFactors, (q1 * q2 * q3) / q) = M := by
    rw [← hNfac]; exact hNM
  have hq1pf : q1.primeFactors = ({q1} : Finset ℕ) := by
    simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq1)
  have hq2pf : q2.primeFactors = ({q2} : Finset ℕ) := by
    simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq2)
  have hq3pf : q3.primeFactors = ({q3} : Finset ℕ) := by
    simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq3)
  have h12 : q1 * q2 ≠ 0 := Nat.mul_ne_zero hq1.ne_zero hq2.ne_zero
  have hfac : (q1 * q2 * q3).primeFactors = ({q1, q2, q3} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h12 hq3.ne_zero, Nat.primeFactors_mul hq1.ne_zero hq2.ne_zero,
      hq1pf, hq2pf, hq3pf]
    ext q
    simp [hne12, hne13, hne23]
  have hdiv1 : (q1 * q2 * q3) / q1 = q2 * q3 := by
    have h : q1 * (q2 * q3) = q1 * q2 * q3 := by ring
    rw [← h]; exact Nat.mul_div_cancel_left (q2 * q3) hq1.pos
  have hdiv2 : (q1 * q2 * q3) / q2 = q1 * q3 := by
    have h : q2 * (q1 * q3) = q1 * q2 * q3 := by ring
    rw [← h]; exact Nat.mul_div_cancel_left (q1 * q3) hq2.pos
  have hdiv3 : (q1 * q2 * q3) / q3 = q1 * q2 := by
    have h : q3 * (q1 * q2) = q1 * q2 * q3 := by ring
    rw [← h]; exact Nat.mul_div_cancel_left (q1 * q2) hq3.pos
  have hn1 : q1 ∉ ({q2, q3} : Finset ℕ) := by simp [hne12, hne13]
  have hn2 : q2 ∉ ({q3} : Finset ℕ) := by simp [hne23]
  have hm : M = q2 * q3 + (q1 * q3 + q1 * q2) := by
    rw [← hNM', hfac, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton,
      hdiv1, hdiv2, hdiv3]
  have hNdiv : N / q1 = q2 * q3 := by
    rw [hNfac]
    have h : q1 * (q2 * q3) = q1 * q2 * q3 := by ring
    rw [← h]; exact Nat.mul_div_cancel_left (q2 * q3) hq1.pos
  rw [hm, hNdiv]
  have hre : q1 * q3 + q1 * q2 = q1 * (q3 + q2) := by ring
  rw [hre, Nat.add_mul_mod_self_left]
