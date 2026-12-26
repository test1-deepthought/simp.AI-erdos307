import Mathlib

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

-- simp.AI include begin: three_prime_side_factor_form sha256=12f03e442381b833c2ef005bbebf9c8c638dd8be524e0cba2b0ed8f3bd998454
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem three_prime_side_factor_form (N : ℕ) (hsq : Squarefree N) (hcard : N.primeFactors.card = 3) :
    ∃ q1 q2 q3 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ Nat.Prime q3 ∧ q1 < q2 ∧ q2 < q3 ∧
      N = q1 * q2 * q3 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.mp hcard
  have hpx : x ∈ N.primeFactors := by rw [hS]; simp
  have hpy : y ∈ N.primeFactors := by rw [hS]; simp
  have hpz : z ∈ N.primeFactors := by rw [hS]; simp
  have hPx : Nat.Prime x := Nat.prime_of_mem_primeFactors hpx
  have hPy : Nat.Prime y := Nat.prime_of_mem_primeFactors hpy
  have hPz : Nat.Prime z := Nat.prime_of_mem_primeFactors hpz
  have hprod : N = x * y * z := by
    have h := prod_primeFactors_squarefree N hsq
    rw [hS] at h
    rw [h]
    simp [hxy, hxz, hyz]
    ring
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · rcases lt_or_gt_of_ne hyz with h2 | h2
    · exact ⟨x, y, z, hPx, hPy, hPz, h1, h2, hprod⟩
    · have hzy : z < y := h2
      rcases lt_or_gt_of_ne hxz with h3 | h3
      · exact ⟨x, z, y, hPx, hPz, hPy, h3, hzy, by rw [hprod]; ring⟩
      · have hzx : z < x := h3
        exact ⟨z, x, y, hPz, hPx, hPy, hzx, h1, by rw [hprod]; ring⟩
  · have hyx : y < x := h1
    rcases lt_or_gt_of_ne hxz with h3 | h3
    · have hxz' : x < z := h3
      exact ⟨y, x, z, hPy, hPx, hPz, hyx, hxz', by rw [hprod]; ring⟩
    · have hzx : z < x := h3
      rcases lt_or_gt_of_ne hyz with h2 | h2
      · exact ⟨y, z, x, hPy, hPz, hPx, h2, hzx, by rw [hprod]; ring⟩
      · have hzy : z < y := h2
        exact ⟨z, y, x, hPz, hPy, hPx, hzy, hyx, by rw [hprod]; ring⟩
-- simp.AI include end: three_prime_side_factor_form
theorem three_prime_side_size_contradiction_core (M N q1 q2 q3 : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hq3 : Nat.Prime q3) (hne12 : q1 ≠ q2) (hne13 : q1 ≠ q3) (hne23 : q2 ≠ q3)
    (hNfac : N = q1 * q2 * q3) (hN30 : N ≠ 30) : M < N := by
  have hpf : N.primeFactors = {q1, q2, q3} := by
    rw [hNfac, Nat.primeFactors_mul (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero,
      Nat.primeFactors_mul hq1.ne_zero hq2.ne_zero, Nat.Prime.primeFactors hq1,
      Nat.Prime.primeFactors hq2, Nat.Prime.primeFactors hq3]
    ext x
    simp [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  have hcard : N.primeFactors.card = 3 := by
    rw [hpf]
    simp [hne12, hne13, hne23]
  obtain ⟨p1, p2, p3, hp1, hp2, hp3, h12, h23, hpN⟩ :=
    three_prime_side_factor_form N hsqN hcard
  have h123 : p1 * p2 * p3 ≠ 30 := by
    intro h
    exact hN30 (hpN.trans h)
  have hlt := three_prime_deriv_lt_prod_sharp p1 p2 p3 hp1 hp2 hp3 h12 h23 h123
  have hpfP : N.primeFactors = {p1, p2, p3} := by
    rw [hpN, Nat.primeFactors_mul (mul_ne_zero hp1.ne_zero hp2.ne_zero) hp3.ne_zero,
      Nat.primeFactors_mul hp1.ne_zero hp2.ne_zero, Nat.Prime.primeFactors hp1,
      Nat.Prime.primeFactors hp2, Nat.Prime.primeFactors hp3]
    ext x
    simp [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  have d1 : N / p1 = p2 * p3 := by
    rw [hpN]
    have h : p1 * p2 * p3 = p1 * (p2 * p3) := by ring
    rw [h, Nat.mul_div_cancel_left (p2 * p3) hp1.pos]
  have d2 : N / p2 = p1 * p3 := by
    rw [hpN]
    have h : p1 * p2 * p3 = p2 * (p1 * p3) := by ring
    rw [h, Nat.mul_div_cancel_left (p1 * p3) hp2.pos]
  have d3 : N / p3 = p1 * p2 := by
    rw [hpN]
    have h : p1 * p2 * p3 = p3 * (p1 * p2) := by ring
    rw [h, Nat.mul_div_cancel_left (p1 * p2) hp3.pos]
  have hne13' : p1 ≠ p3 := by omega
  have hMval : M = p1 * p2 + p1 * p3 + p2 * p3 := by
    rw [← hNM, hpfP]
    have h1 : p1 ∉ ({p2, p3} : Finset ℕ) := by
      simp [h12.ne, hne13']
    have h2 : p2 ∉ ({p3} : Finset ℕ) := by
      simp [h23.ne]
    have hsum : ∑ x ∈ ({p1, p2, p3} : Finset ℕ), N / x
        = N / p1 + (N / p2 + N / p3) := by
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    rw [hsum, d1, d2, d3]
    ring
  rw [hMval, hpN]
  exact hlt
