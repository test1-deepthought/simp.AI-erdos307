import Mathlib

-- three-prime side: partner value M = D(N) and the strict size separation M < N

-- simp.AI include begin: three_prime_deriv_lt_prod_sharp sha256=ad1521c0214aa76804ec2f61f0f1a1de982becb418fee6a9cb009f123dfb5b18
theorem three_prime_deriv_lt_prod_sharp (q1 q2 q3 : ℕ) (hp1 : Nat.Prime q1) (hp2 : Nat.Prime q2)
    (hp3 : Nat.Prime q3) (hne12 : q1 < q2) (hne23 : q2 < q3) (h30 : q1 * q2 * q3 ≠ 30) :
    q1 * q2 + q1 * q3 + q2 * q3 < q1 * q2 * q3 := by
  have h1 : 2 ≤ q1 := hp1.two_le
  have h2 : 2 ≤ q2 := hp2.two_le
  have h3 : 2 ≤ q3 := hp3.two_le
  have key : (1 : ℚ) / q1 + 1 / q2 + 1 / q3 < 1 := by
    rcases lt_or_ge q1 3 with hlt | hge
    · have hq1eq : q1 = 2 := by omega
      rcases lt_or_ge q2 4 with hlt2 | hge2
      · have hq2eq : q2 = 3 := by omega
        have hne4 : q3 ≠ 4 := by
          intro hh
          rw [hh] at hp3
          norm_num at hp3
        have hq3ge5 : 5 ≤ q3 := by omega
        have hne5 : q3 ≠ 5 := by
          intro hh
          apply h30
          rw [hq1eq, hq2eq, hh]
        have hne6 : q3 ≠ 6 := by
          intro hh
          rw [hh] at hp3
          norm_num at hp3
        have hq3ge7 : 7 ≤ q3 := by omega
        have h7 : (7 : ℚ) ≤ q3 := by exact_mod_cast hq3ge7
        have a3 : (1 : ℚ) / q3 ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) h7
        have e1 : (1 : ℚ) / q1 = 1 / 2 := by rw [hq1eq]; norm_num
        have e2 : (1 : ℚ) / q2 = 1 / 3 := by rw [hq2eq]; norm_num
        rw [e1, e2]
        linarith
      · have h4 : (4 : ℚ) ≤ q2 := by exact_mod_cast hge2
        have hq3ge5 : 5 ≤ q3 := by omega
        have h5 : (5 : ℚ) ≤ q3 := by exact_mod_cast hq3ge5
        have e1 : (1 : ℚ) / q1 = 1 / 2 := by rw [hq1eq]; norm_num
        have a2 : (1 : ℚ) / q2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
        have a3 : (1 : ℚ) / q3 ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h5
        rw [e1]
        linarith
    · have hq2ge : 4 ≤ q2 := by omega
      have hq3ge : 5 ≤ q3 := by omega
      have h4 : (4 : ℚ) ≤ q2 := by exact_mod_cast hq2ge
      have h5 : (5 : ℚ) ≤ q3 := by exact_mod_cast hq3ge
      have h3' : (3 : ℚ) ≤ q1 := by exact_mod_cast hge
      have a1 : (1 : ℚ) / q1 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3'
      have a2 : (1 : ℚ) / q2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      have a3 : (1 : ℚ) / q3 ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h5
      linarith
  have hq1 : (0 : ℚ) < q1 := by
    have : (2 : ℚ) ≤ q1 := by exact_mod_cast h1
    linarith
  have hq2 : (0 : ℚ) < q2 := by
    have : (2 : ℚ) ≤ q2 := by exact_mod_cast h2
    linarith
  have hq3 : (0 : ℚ) < q3 := by
    have : (2 : ℚ) ≤ q3 := by exact_mod_cast h3
    linarith
  have hpos : (0 : ℚ) < (q1 : ℚ) * q2 * q3 := by positivity
  have m := mul_lt_mul_of_pos_right key hpos
  have hL : (1 / (q1 : ℚ) + 1 / q2 + 1 / q3) * (q1 * q2 * q3)
      = (q2 : ℚ) * q3 + (q1 : ℚ) * q3 + (q1 : ℚ) * q2 := by
    field_simp
  have hR : (1 : ℚ) * ((q1 : ℚ) * q2 * q3) = (q1 : ℚ) * q2 * q3 := by ring
  rw [hL, hR] at m
  have m2 : ((q1 * q2 + q1 * q3 + q2 * q3 : ℕ) : ℚ) < ((q1 * q2 * q3 : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast m2
-- simp.AI include end: three_prime_deriv_lt_prod_sharp
theorem three_prime_side_value_form (M N q1 q2 q3 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3)
    (hne12 : q1 ≠ q2) (hne13 : q1 ≠ q3) (hne23 : q2 ≠ q3) (hNfac : N = q1 * q2 * q3)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M = q1 * q2 + q1 * q3 + q2 * q3 := by
  have hq1pf : q1.primeFactors = ({q1} : Finset ℕ) := by simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq1)
  have hq2pf : q2.primeFactors = ({q2} : Finset ℕ) := by simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq2)
  have hq3pf : q3.primeFactors = ({q3} : Finset ℕ) := by simpa using (Nat.primeFactors_prime_pow (k := 1) (by norm_num) hq3)
  have h12 : q1 * q2 ≠ 0 := Nat.mul_ne_zero hq1.ne_zero hq2.ne_zero
  have hfac : (q1 * q2 * q3).primeFactors = ({q1, q2, q3} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h12 hq3.ne_zero, Nat.primeFactors_mul hq1.ne_zero hq2.ne_zero, hq1pf, hq2pf, hq3pf]
    ext q
    simp [hne12, hne13, hne23]
  have hdiv1 : (q1 * q2 * q3) / q1 = q2 * q3 := by
    have h : q1 * (q2 * q3) = q1 * q2 * q3 := by ring
    rw [← h]
    exact Nat.mul_div_cancel_left (q2 * q3) hq1.pos
  have hdiv2 : (q1 * q2 * q3) / q2 = q1 * q3 := by
    have h : q2 * (q1 * q3) = q1 * q2 * q3 := by ring
    rw [← h]
    exact Nat.mul_div_cancel_left (q1 * q3) hq2.pos
  have hdiv3 : (q1 * q2 * q3) / q3 = q1 * q2 := by
    have h : q3 * (q1 * q2) = q1 * q2 * q3 := by ring
    rw [← h]
    exact Nat.mul_div_cancel_left (q1 * q2) hq3.pos
  have hn1 : q1 ∉ ({q2, q3} : Finset ℕ) := by simp [hne12, hne13]
  have hn2 : q2 ∉ ({q3} : Finset ℕ) := by simp [hne23]
  have hsum : (∑ q ∈ (q1 * q2 * q3).primeFactors, (q1 * q2 * q3) / q) = q2 * q3 + (q1 * q3 + q1 * q2) := by
    rw [hfac, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton, hdiv1, hdiv2, hdiv3]
  have hMform : M = q2 * q3 + (q1 * q3 + q1 * q2) := by
    rw [← hNM, hNfac]
    exact hsum
  rw [hMform]
  ring

theorem three_prime_side_partner_lt (M N q1 q2 q3 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hq3 : Nat.Prime q3) (h12 : q1 < q2) (h23 : q2 < q3) (hNfac : N = q1 * q2 * q3)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hN30 : N ≠ 30) : M < N := by
  have hne12 : q1 ≠ q2 := by omega
  have hne13 : q1 ≠ q3 := by omega
  have hne23 : q2 ≠ q3 := by omega
  have hval := three_prime_side_value_form M N q1 q2 q3 hq1 hq2 hq3 hne12 hne13 hne23 hNfac hNM
  have h30 : q1 * q2 * q3 ≠ 30 := by
    intro h
    exact hN30 (by rw [hNfac, h])
  have hlt := three_prime_deriv_lt_prod_sharp q1 q2 q3 hq1 hq2 hq3 h12 h23 h30
  rw [hval, hNfac]
  exact hlt
