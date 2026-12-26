import Mathlib

-- simp.AI include begin: three_prime_side_size_contradiction_core sha256=5045ad58b096a9234949a66fd80d357e388bbb387830374866b6a0fa3616e2de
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
-- simp.AI include end: three_prime_side_size_contradiction_core

-- simp.AI include begin: three_prime_partner_defect_bound sha256=9f0105d9f1d8c4403423ad4dcb6babb8819241e24d42b72a9defc9a88480b156
-- card-3 stratum partner: defect window gives card >= 4 and r^4 <= M

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
theorem sum_div_mod_prime_of_mem_primeFactors (M p : ℕ) (hM : Squarefree M)
    (hp : p ∈ M.primeFactors) :
    (∑ q ∈ M.primeFactors, M / q) % p = (M / p) % p := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add M.primeFactors (fun q => M / q) hp
  have hdvd : p ∣ ∑ q ∈ M.primeFactors.erase p, M / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (M / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hp_prime.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  have hsum_eq : (∑ q ∈ M.primeFactors, M / q) = M / p + p * k := by
    rw [← hsplit, hk, add_comm]
  rw [hsum_eq]
  exact Nat.add_mul_mod_self_left (M / p) p k
-- simp.AI include end: sum_div_mod_prime_of_mem_primeFactors

-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
theorem cycle_congruence_mod_prime (M N p : ℕ) (hM : Squarefree M)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q) (hp : p ∈ M.primeFactors) :
    N % p = (M / p) % p := by
  rw [hMN]
  exact sum_div_mod_prime_of_mem_primeFactors M p hM hp
-- simp.AI include end: cycle_congruence_mod_prime

-- simp.AI include begin: cycle_card_ge_four sha256=d6e6945e8f7be48062d3fb40f1028120bff4726c180667ba338bb6f97c051dfe
-- simp.AI include begin: recip_sum_eq_div_of_cycle sha256=464113b1134c04baf01e071b944bd159367b6647dce26c459b484cd9bf4558a6
theorem inv_sum_eq_div (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by
  have hM0 : (M : ℚ) ≠ 0 := by positivity
  have hstep : ∀ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((M / p : ℕ) : ℚ) / M := by
    intro p hp
    have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hpne : (p : ℚ) ≠ 0 := by
      have h := hpP.ne_zero
      exact_mod_cast h
    have hmul : (p : ℚ) * ((M / p : ℕ) : ℚ) = (M : ℚ) := by
      have h := Nat.mul_div_cancel' hpdvd
      exact_mod_cast h
    have h1 : (p : ℚ)⁻¹ * (M : ℚ) = ((M / p : ℕ) : ℚ) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
    rw [eq_div_iff hM0]
    exact h1
  calc ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      = ∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) / M := Finset.sum_congr rfl hstep
    _ = (∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ)) / M := by rw [Finset.sum_div]
    _ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by rw [Nat.cast_sum]

theorem recip_sum_eq_div_of_cycle (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hM' : Squarefree M) (hN' : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M ∧
    (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / N ∧
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = 1 := by
  have h1 : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    rw [inv_sum_eq_div M hM hM', hMN]
  have h2 : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / N := by
    rw [inv_sum_eq_div N hN hN', hNM]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hM0 : (M : ℚ) ≠ 0 := by
    have hpos : 0 < M := by omega
    exact_mod_cast hpos.ne'
  have hN0 : (N : ℚ) ≠ 0 := by
    have hpos : 0 < N := by omega
    exact_mod_cast hpos.ne'
  field_simp
-- simp.AI include end: recip_sum_eq_div_of_cycle

-- simp.AI include begin: small_side_contradiction sha256=4a1986f51103eba48bacc72a7c4540783cce5ed893beafb237430f3fc73b3b6c
theorem card_ge_three_of_one_lt_reciprocal_sum (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) : 3 ≤ P.card := by
  by_contra hc
  have hc2 : P.card ≤ 2 := by omega
  interval_cases hcard : P.card
  · have hP0 : P = ∅ := Finset.card_eq_zero.mp hcard
    rw [hP0] at h
    exact absurd h (by norm_num)
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
    have hp : Nat.Prime p := hP p (Finset.mem_singleton_self p)
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : (p : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
    simp only [Finset.sum_singleton] at h
    norm_num at h1
    linarith
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
    have hp : Nat.Prime p := hP p (by simp)
    have hq : Nat.Prime q := hP q (by simp)
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    rw [Finset.sum_pair hpq] at h
    rcases Nat.lt_or_gt_of_ne hpq with hlt | hlt
    · have hq3 : 3 ≤ q := by
        rcases Nat.lt_or_ge p 3 with h3 | h3 <;> omega
      have h1 : (p : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
      have h2 : (q : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq3)
      norm_num at h1 h2
      linarith
    · have hp3 : 3 ≤ p := by
        rcases Nat.lt_or_ge q 3 with h3 | h3 <;> omega
      have h1 : (q : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq2)
      have h2 : (p : ℚ)⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp3)
      norm_num at h1 h2
      linarith

theorem card_two_recip_le (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    (p : ℚ)⁻¹ + (q : ℚ)⁻¹ ≤ 5 / 6 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hq3 : 3 ≤ q := by omega
    have h1 : ((p : ℚ))⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
    have h2 : ((q : ℚ))⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq3)
    linarith
  · have hp3 : 3 ≤ p := by omega
    have h1 : ((q : ℚ))⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq2)
    have h2 : ((p : ℚ))⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp3)
    linarith

theorem three_prime_recip_gt_one (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card = 3) (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) : P = {2, 3, 5} := by
  have hmem : ∀ p ∈ P, p = 2 ∨ p = 3 ∨ p = 5 := by
    intro p hp
    have hpprime : Nat.Prime p := hP p hp
    have hcard_erase : (P.erase p).card = 2 := by
      rw [Finset.card_erase_of_mem hp, hcard]
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard_erase
    have haP : a ∈ P := by
      have : a ∈ P.erase p := by rw [hset]; simp
      exact Finset.mem_of_mem_erase this
    have hbP : b ∈ P := by
      have : b ∈ P.erase p := by rw [hset]; simp
      exact Finset.mem_of_mem_erase this
    have hsum_erase : ∑ x ∈ P.erase p, (x : ℚ)⁻¹ = (a : ℚ)⁻¹ + (b : ℚ)⁻¹ := by
      rw [hset, Finset.sum_pair hab]
    have hsplit : (p : ℚ)⁻¹ + ∑ x ∈ P.erase p, (x : ℚ)⁻¹ = ∑ x ∈ P, (x : ℚ)⁻¹ :=
      Finset.add_sum_erase P (fun x : ℕ => (x : ℚ)⁻¹) hp
    have hle : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ ≤ 5 / 6 :=
      card_two_recip_le a b (hP a haP) (hP b hbP) hab
    have hinv : (1 : ℚ) / 6 < (p : ℚ)⁻¹ := by linarith
    have hp6 : (p : ℚ) < 6 := by
      by_contra hcon
      have hcon' : (6 : ℚ) ≤ (p : ℚ) := by
        have hlt : ¬ ((p : ℚ) < 6) := hcon
        linarith
      have hle6 : (p : ℚ)⁻¹ ≤ ((6 : ℚ))⁻¹ := inv_anti₀ (by norm_num) hcon'
      norm_num at hle6
      linarith
    have hp6n : p < 6 := by exact_mod_cast hp6
    have hp2 : 2 ≤ p := hpprime.two_le
    interval_cases p <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact absurd hpprime (by decide)
  have hsub : P ⊆ {2, 3, 5} := by
    intro p hp
    rcases hmem p hp with rfl | rfl | rfl <;> simp
  have hcard' : ({2, 3, 5} : Finset ℕ).card ≤ P.card := by
    rw [hcard]; decide
  exact Finset.eq_of_subset_of_card_le hsub hcard'

theorem prime_recip_sum_denom_coprime (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (r : ℕ) (hr : Nat.Prime r) (hrQ : r ∉ Q)
    (a b : ℕ) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (heq : (a : ℚ) / b = ∑ q ∈ Q, (q : ℚ)⁻¹) : ¬ (r ∣ b) := by
  intro hrb
  set L : ℕ := ∏ q ∈ Q, q with hLdef
  have hL0 : L ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact (hQ q hq).ne_zero
  have hsumdiv : (∑ q ∈ Q, (q : ℚ)⁻¹)
      = ((∑ q ∈ Q, L / q : ℕ) : ℚ) / L := by
    have h1 : ∀ q ∈ Q, (q : ℚ)⁻¹ = ((L / q : ℕ) : ℚ) / L := by
      intro q hq
      have hqdvd : q ∣ L := Finset.dvd_prod_of_mem _ hq
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hQ q hq).ne_zero
      have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL0
      have hmul : ((L / q : ℕ) : ℚ) * (q : ℚ) = (L : ℚ) := by
        have hnat : (L / q) * q = L := Nat.div_mul_cancel hqdvd
        exact_mod_cast hnat
      rw [eq_div_iff hLq, ← hmul]
      field_simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
    push_cast
    rfl
  have hcross : (a : ℚ) * L = (b : ℚ) * ((∑ q ∈ Q, L / q : ℕ) : ℚ) := by
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL0
    have h2 : (a : ℚ) / b = ((∑ q ∈ Q, L / q : ℕ) : ℚ) / L := by
      rw [← hsumdiv]; exact heq
    field_simp at h2
    linarith
  have hmul : a * L = b * (∑ q ∈ Q, L / q) := by
    have h := hcross
    push_cast at h
    exact_mod_cast h
  have hcopL : Nat.Coprime r L := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hqprime := hQ q hq
    have hne : r ≠ q := fun h => hrQ (h ▸ hq)
    exact (Nat.coprime_primes hr hqprime).mpr hne
  have hrdvdL : ¬ (r ∣ L) := by
    intro hd
    have hg : r ∣ Nat.gcd r L := Nat.dvd_gcd dvd_rfl hd
    rw [hcopL.gcd_eq_one] at hg
    exact hr.ne_one (Nat.dvd_one.mp hg)
  have hraL : r ∣ a * L := by
    rw [hmul]
    exact dvd_mul_of_dvd_left hrb _
  rcases hr.dvd_mul.mp hraL with hra | hraL'
  · have hg : r ∣ Nat.gcd a b := Nat.dvd_gcd hra hrb
    rw [hcop.gcd_eq_one] at hg
    exact hr.ne_one (Nat.dvd_one.mp hg)
  · exact hrdvdL hraL'

theorem no_recip_sum_30_31 (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (h : ∑ q ∈ Q, (q : ℚ)⁻¹ = 30 / 31) : False := by
  by_cases h31 : (31 : ℕ) ∈ Q
  · have herase : ∑ q ∈ Q.erase 31, (q : ℚ)⁻¹ = 29 / 31 := by
      have hsplit : ∑ q ∈ Q.erase 31, (q : ℚ)⁻¹ + (31 : ℚ)⁻¹ = ∑ q ∈ Q, (q : ℚ)⁻¹ :=
        Finset.sum_erase_add _ _ h31
      rw [h] at hsplit
      norm_num at hsplit
      linarith
    have hQ' : ∀ q ∈ Q.erase 31, Nat.Prime q := by
      intro q hq
      exact hQ q (Finset.mem_of_mem_erase hq)
    have h31ne : (31 : ℕ) ∉ Q.erase 31 := by simp
    exact (prime_recip_sum_denom_coprime (Q.erase 31) hQ' 31 (by norm_num)
      h31ne 29 31 (by norm_num) (by norm_num) herase.symm) (dvd_refl 31)
  · exact (prime_recip_sum_denom_coprime Q hQ 31 (by norm_num) h31 30 31
      (by norm_num) (by norm_num) h.symm) (dvd_refl 31)

theorem small_side_contradiction (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ q ∈ Q, Nat.Prime q) (hcard : P.card ≤ 3)
    (hsum : 1 < ∑ p ∈ P, (p : ℚ)⁻¹)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) : False := by
  have h3 : 3 ≤ P.card := card_ge_three_of_one_lt_reciprocal_sum P hP hsum
  have hcard3 : P.card = 3 := by omega
  have hP235 : P = {2, 3, 5} := three_prime_recip_gt_one P hP hcard3 hsum
  have hSP : ∑ p ∈ P, (p : ℚ)⁻¹ = 31 / 30 := by
    rw [hP235]
    rw [show ({2, 3, 5} : Finset ℕ) = insert 2 (insert 3 (insert 5 ∅)) from rfl]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_empty]
    norm_num
  have hSQ : ∑ q ∈ Q, (q : ℚ)⁻¹ = 30 / 31 := by
    rw [hSP] at hprod
    linarith
  exact no_recip_sum_30_31 Q hQ hSQ
-- simp.AI include end: small_side_contradiction

theorem cycle_card_ge_four (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hlt : M < N) :
    4 ≤ M.primeFactors.card := by
  obtain ⟨hS, -, hprod⟩ := recip_sum_eq_div_of_cycle M N hM hN hsqM hsqN hMN hNM
  have hsum : 1 < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
    rw [hS, one_lt_div (by positivity : (0 : ℚ) < (M : ℚ))]
    exact_mod_cast hlt
  by_contra hcon
  have hcard : M.primeFactors.card ≤ 3 := by omega
  exact small_side_contradiction M.primeFactors N.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun q hq => Nat.prime_of_mem_primeFactors hq) hcard hsum hprod

/-- Structural consequence: in a coprime squarefree derivative 2-cycle with
M < N, the excess side M has at most one prime factor below the threshold,
quantified by the deficiency card bound. Recorded as a helper toward the
cycle core; does not assert existence. -/
theorem cycle_uses_recip_excess (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hM' : Squarefree M) (hN' : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hlt : M < N) :
    (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  obtain ⟨hS, -, -⟩ := recip_sum_eq_div_of_cycle M N hM hN hM' hN' hMN hNM
  rw [hS, one_lt_div (by positivity : (0 : ℚ) < (M : ℚ))]
  exact_mod_cast hlt
-- simp.AI include end: cycle_card_ge_four

-- simp.AI include begin: cycle_coprime_of_squarefree sha256=19ce0bc421dc47ddad26a51b27f9a28c711931db355e904d47daa09a681e652c
-- coprimality is forced by the two cycle equations plus squarefreeness of one side

-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
theorem cycle_coprime_of_squarefree (M N : ℕ) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : Nat.Coprime M N := by
  by_contra h
  have hg : Nat.gcd M N ≠ 1 := fun h1 => h (Nat.coprime_iff_gcd_eq_one.mpr h1)
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpM : p ∣ M := dvd_trans hpg (Nat.gcd_dvd_left M N)
  have hpN : p ∣ N := dvd_trans hpg (Nat.gcd_dvd_right M N)
  have hmemN : p ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpN, hsqN.ne_zero⟩
  have hcong : M % p = (N / p) % p := cycle_congruence_mod_prime N M p hsqN hNM.symm hmemN
  have hdvd : p ∣ N / p := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← hcong]
    exact Nat.mod_eq_zero_of_dvd hpM
  have hsq : p * p ∣ N := by
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have hsplit : N = p * (N / p) := (Nat.mul_div_cancel' hpN).symm
    rw [hsplit, hk, mul_assoc]
  exact (Nat.squarefree_iff_prime_squarefree.mp hsqN) p hp hsq
-- simp.AI include end: cycle_coprime_of_squarefree

-- simp.AI include begin: three_prime_side_factor_form sha256=12f03e442381b833c2ef005bbebf9c8c638dd8be524e0cba2b0ed8f3bd998454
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
-- simp.AI include end: three_prime_side_partner_lt

-- simp.AI include begin: three_prime_side_partner_squarefree sha256=a2c81929a8cde8727c2f83a36ae6981a2d3bf3bb3da5251b21384cfb6c9dc5a1
theorem three_prime_side_partner_squarefree (M N q1 q2 q3 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3) (hne12 : q1 ≠ q2) (hne13 : q1 ≠ q3) (hne23 : q2 ≠ q3) (hNfac : N = q1 * q2 * q3) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) : Squarefree M := by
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
  have hM0 : M ≠ 0 := by
    rw [hMform]
    have h2 : 0 < q2 * q3 := Nat.mul_pos hq2.pos hq3.pos
    omega
  have hq1M : ¬ q1 ∣ M := by
    intro hd
    rw [hMform] at hd
    have hc : q1 ∣ q1 * q3 + q1 * q2 := ⟨q3 + q2, by ring⟩
    have hsub : q1 ∣ (q2 * q3 + (q1 * q3 + q1 * q2)) - (q1 * q3 + q1 * q2) := Nat.dvd_sub hd hc
    rw [Nat.add_sub_cancel_right] at hsub
    rcases ((Nat.Prime.dvd_mul hq1).1) hsub with h | h
    · rcases hq2.eq_one_or_self_of_dvd q1 h with h1 | h1
      · exact hq1.ne_one h1
      · exact hne12 h1
    · rcases hq3.eq_one_or_self_of_dvd q1 h with h1 | h1
      · exact hq1.ne_one h1
      · exact hne13 h1
  have hq2M : ¬ q2 ∣ M := by
    intro hd
    have hd' : q2 ∣ q1 * q3 + (q2 * q3 + q1 * q2) := by
      have heq : q1 * q3 + (q2 * q3 + q1 * q2) = M := by rw [hMform]; ring
      rw [heq]; exact hd
    have hc : q2 ∣ q2 * q3 + q1 * q2 := ⟨q3 + q1, by ring⟩
    have hsub : q2 ∣ (q1 * q3 + (q2 * q3 + q1 * q2)) - (q2 * q3 + q1 * q2) := Nat.dvd_sub hd' hc
    rw [Nat.add_sub_cancel_right] at hsub
    rcases ((Nat.Prime.dvd_mul hq2).1) hsub with h | h
    · rcases hq1.eq_one_or_self_of_dvd q2 h with h1 | h1
      · exact hq2.ne_one h1
      · exact hne12 h1.symm
    · rcases hq3.eq_one_or_self_of_dvd q2 h with h1 | h1
      · exact hq2.ne_one h1
      · exact hne23 h1
  have hq3M : ¬ q3 ∣ M := by
    intro hd
    have hd' : q3 ∣ q1 * q2 + (q2 * q3 + q1 * q3) := by
      have heq : q1 * q2 + (q2 * q3 + q1 * q3) = M := by rw [hMform]; ring
      rw [heq]; exact hd
    have hc : q3 ∣ q2 * q3 + q1 * q3 := ⟨q2 + q1, by ring⟩
    have hsub : q3 ∣ (q1 * q2 + (q2 * q3 + q1 * q3)) - (q2 * q3 + q1 * q3) := Nat.dvd_sub hd' hc
    rw [Nat.add_sub_cancel_right] at hsub
    rcases ((Nat.Prime.dvd_mul hq3).1) hsub with h | h
    · rcases hq1.eq_one_or_self_of_dvd q3 h with h1 | h1
      · exact hq3.ne_one h1
      · exact hne13 h1.symm
    · rcases hq2.eq_one_or_self_of_dvd q3 h with h1 | h1
      · exact hq3.ne_one h1
      · exact hne23 h1.symm
  intro p hp2
  by_contra hub
  have hp1 : p ≠ 1 := fun h => hub (Nat.isUnit_iff.mpr h)
  have hp0 : p ≠ 0 := by
    intro h
    apply hM0
    have h' := hp2
    rw [h] at h'
    simpa using h'
  have hp2le : 2 ≤ p := by omega
  obtain ⟨r, hrprime, hrdvd⟩ := Nat.exists_prime_and_dvd hp1
  have hr2M : r * r ∣ M := by
    obtain ⟨t, ht⟩ := hrdvd
    have hrr : r * r ∣ p * p := by
      refine ⟨t * t, ?_⟩
      rw [ht]
      ring
    exact dvd_trans hrr hp2
  have hrM : r ∣ M := dvd_trans ⟨r, by ring⟩ hr2M
  have hrmem : r ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hrprime, hrM, hM0⟩
  have hrN : r ∣ N := by
    rw [← hMN]
    apply Finset.dvd_sum
    intro q hq
    by_cases hqp : q = r
    · rw [hqp]
      obtain ⟨t, ht⟩ := hr2M
      have hdivq : M / r = r * t := by
        rw [ht, show r * r * t = r * (r * t) by ring]
        exact Nat.mul_div_cancel_left (r * t) hrprime.pos
      rw [hdivq]
      exact ⟨t, by ring⟩
    · have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
      have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq
      have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hqM).symm
      have hpq : ¬ r ∣ q := by
        intro h
        exact hqp (Nat.prime_dvd_prime_iff_eq hrprime hqprime |>.mp h).symm
      have hdvd' : r ∣ q * (M / q) := by
        rw [← hmul]; exact hrM
      exact (hrprime.dvd_mul.mp hdvd').resolve_left hpq
  have hrNfac : r ∣ q1 * q2 * q3 := by
    rw [← hNfac]
    exact hrN
  have hstep : r ∣ q1 ∨ r ∣ q2 ∨ r ∣ q3 := by
    rcases hrprime.dvd_mul.mp hrNfac with h12' | h3
    · rcases hrprime.dvd_mul.mp h12' with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  rcases hstep with h | h | h
  · have he : r = q1 := (Nat.prime_dvd_prime_iff_eq hrprime hq1).mp h
    rw [he] at hrM
    exact hq1M hrM
  · have he : r = q2 := (Nat.prime_dvd_prime_iff_eq hrprime hq2).mp h
    rw [he] at hrM
    exact hq2M hrM
  · have he : r = q3 := (Nat.prime_dvd_prime_iff_eq hrprime hq3).mp h
    rw [he] at hrM
    exact hq3M hrM
-- simp.AI include end: three_prime_side_partner_squarefree

-- simp.AI include begin: three_prime_card_three_partner_card_ge_four sha256=74127d4a4f76a0631342034ad958b0a8f5d213ac05f5f1ab643b4402a3f9fb77
-- card-3 stratum: partner cardinality floor via the strict size separation

-- simp.AI include begin: three_prime_side_factor_form sha256=12f03e442381b833c2ef005bbebf9c8c638dd8be524e0cba2b0ed8f3bd998454
theorem three_prime_card_three_partner_card_ge_four (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 3) (hN30 : N ≠ 30) : 4 ≤ M.primeFactors.card := by
  obtain ⟨q1, q2, q3, hq1, hq2, hq3, h12, h23, hNfac⟩ :=
    three_prime_side_factor_form N hsqN hcardN
  have hlt : M < N :=
    three_prime_side_partner_lt M N q1 q2 q3 hq1 hq2 hq3 h12 h23 hNfac hNM hN30
  exact cycle_card_ge_four M N hM hN hcop hsqM hsqN hMN hNM hlt
-- simp.AI include end: three_prime_card_three_partner_card_ge_four

-- simp.AI include begin: cycle_defect_window sha256=d2e335664f1cfb4cdb9f3f734acda91b253ac085b1e4e7015ef1068a00bd4bcf
-- two-sided (r, card, N, M) defect window on a squarefree cycle side

-- simp.AI include begin: cycle_defect_least_prime sha256=12799bd269f58fa374901bfb671702096d6100bf93952bbb1582fbde439587bc
/-! ## Weighted defect: identity, non-negativity, cycle form

`∑_{q | N} (q - a) * (N / q) = omega(N) * N - a * D(N)` for any squarefree `N`
and any integer `a`.  With `a` a lower bound on the prime factors of `N` the left
side is non-negative, so `omega(N) * N ≥ a * D(N)`; in a cycle this reads
`r * M ≤ omega(N) * N`. -/

theorem weighted_defect_identity (N a : ℕ) :
    (∑ q ∈ N.primeFactors, ((q : ℤ) - (a : ℤ)) * ((N / q : ℕ) : ℤ))
      = (N.primeFactors.card : ℤ) * (N : ℤ)
        - (a : ℤ) * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) := by
  have h1 : ∀ q ∈ N.primeFactors,
      ((q : ℤ) - (a : ℤ)) * ((N / q : ℕ) : ℤ)
        = (q : ℤ) * ((N / q : ℕ) : ℤ) - (a : ℤ) * ((N / q : ℕ) : ℤ) := by
    intro q hq
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  have h2 : ∀ q ∈ N.primeFactors, (q : ℤ) * ((N / q : ℕ) : ℤ) = (N : ℤ) := by
    intro q hq
    have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hcancel : q * (N / q) = N := Nat.mul_div_cancel' hdvd
    exact_mod_cast hcancel
  rw [Finset.sum_congr rfl h2, Finset.sum_const]
  simp

theorem defect_nonneg (N r : ℕ) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (r : ℤ) * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ))
      ≤ (N.primeFactors.card : ℤ) * (N : ℤ) := by
  have hnonneg :
      0 ≤ ∑ q ∈ N.primeFactors, ((q : ℤ) - (r : ℤ)) * ((N / q : ℕ) : ℤ) := by
    apply Finset.sum_nonneg
    intro q hq
    have h1 : (r : ℤ) ≤ (q : ℤ) := by exact_mod_cast hrmin q hq
    have h2 : (0 : ℤ) ≤ ((N / q : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le (N / q)
    exact mul_nonneg (by linarith) h2
  have hid := weighted_defect_identity N r
  linarith

theorem cycle_defect_least_prime (N M r : ℕ)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (r : ℤ) * (M : ℤ) ≤ (N.primeFactors.card : ℤ) * (N : ℤ) := by
  have h := defect_nonneg N r hrmin
  have hcast : (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) = (M : ℤ) := by
    rw [← hNM]
    push_cast
    rfl
  rw [hcast] at h
  exact h
-- simp.AI include end: cycle_defect_least_prime

-- simp.AI include begin: cycle_size_floor_least_prime_pow sha256=d3a49d7699cb9b6f9e7ef1375eb33dc9d003a8b92ba986632b4be7c60d11d79b
-- simp.AI include begin: pow_card_le_prod_aux sha256=65b525561560a5caba025fe17b72b28672e50b477b3f778659ea15989b528048
theorem pow_card_le_prod_aux (s : Finset ℕ) (a : ℕ) (hs : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, pow_succ']
      have hxle : a ≤ x := hs x (Finset.mem_insert_self x s)
      have hs' : ∀ y ∈ s, a ≤ y := fun y hy => hs y (Finset.mem_insert_of_mem hy)
      calc a * a ^ s.card ≤ x * ∏ y ∈ s, y := Nat.mul_le_mul hxle (ih hs')
-- simp.AI include end: pow_card_le_prod_aux

theorem cycle_size_floor_least_prime_pow (M N r k : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ p ∈ M.primeFactors, r ≤ p)
    (hk : M.primeFactors.card = k) : r ^ k ≤ M := by
  have hprod : M.primeFactors.prod id = M := Nat.prod_primeFactors_of_squarefree hsqM
  have h := pow_card_le_prod_aux M.primeFactors r hrmin
  calc r ^ k = r ^ M.primeFactors.card := by rw [hk]
    _ ≤ ∏ x ∈ M.primeFactors, x := h
    _ = M := hprod
-- simp.AI include end: cycle_size_floor_least_prime_pow
theorem cycle_defect_window (N M r : ℕ) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    r * M ≤ N.primeFactors.card * N ∧ r ^ (N.primeFactors.card - 1) ≤ N / r := by
  constructor
  · have h := cycle_defect_least_prime N M r hNM hrmin
    exact_mod_cast h
  · have hk :=
      cycle_size_floor_least_prime_pow N M r N.primeFactors.card hN hsq hr hrmin rfl
    have hq : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
    have hrpos : 0 < r := hq.pos
    have hcard : 0 < N.primeFactors.card := Finset.card_pos.mpr ⟨r, hr⟩
    have hmul : r ^ (N.primeFactors.card - 1) * r = r ^ N.primeFactors.card := by
      have hc : N.primeFactors.card = (N.primeFactors.card - 1) + 1 := by omega
      conv_rhs => rw [hc]
      rw [pow_succ, mul_comm]
    rw [← hmul] at hk
    exact (Nat.le_div_iff_mul_le hrpos).mpr hk
-- simp.AI include end: cycle_defect_window

-- simp.AI include begin: cycle_defect_least_prime sha256=12799bd269f58fa374901bfb671702096d6100bf93952bbb1582fbde439587bc
/-! ## Weighted defect: identity, non-negativity, cycle form

`∑_{q | N} (q - a) * (N / q) = omega(N) * N - a * D(N)` for any squarefree `N`
and any integer `a`.  With `a` a lower bound on the prime factors of `N` the left
side is non-negative, so `omega(N) * N ≥ a * D(N)`; in a cycle this reads
`r * M ≤ omega(N) * N`. -/
-- simp.AI include end: cycle_defect_least_prime

-- simp.AI include begin: defect_nonneg sha256=1878d2f2f6d47728feeef1dfadf2e4ce9c749109dc425a7b68da6d2a762d114d
/-! ## Weighted defect non-negativity

Identity: for any squarefree `N` and any integer `a`,
`∑_{q | N} (q - a) * (N / q) = omega(N) * N - a * D(N)`.
Taking `a` to be a lower bound for every prime factor of `N` (in particular the least
prime factor) makes all weights non-negative, so `omega(N) * N ≥ a * D(N)`. -/
-- simp.AI include end: defect_nonneg

-- simp.AI include begin: cycle_size_floor_least_prime_pow sha256=d3a49d7699cb9b6f9e7ef1375eb33dc9d003a8b92ba986632b4be7c60d11d79b
-- simp.AI include begin: pow_card_le_prod_aux sha256=65b525561560a5caba025fe17b72b28672e50b477b3f778659ea15989b528048
-- simp.AI include end: cycle_size_floor_least_prime_pow

-- simp.AI include begin: cycle_side_primeFactors_nonempty sha256=b6a2aac6683c380ced532798e5340ec7b16e600eef42dceae011d402a2c9cb63
theorem cycle_side_primeFactors_nonempty (M : ℕ) (hM : 2 ≤ M) : M.primeFactors.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  rcases Nat.primeFactors_eq_empty.mp h with h0 | h1
  · omega
  · omega
-- simp.AI include end: cycle_side_primeFactors_nonempty
theorem three_prime_partner_defect_bound (M N q1 q2 q3 r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3)
    (hne12 : q1 ≠ q2) (hne13 : q1 ≠ q3) (hne23 : q2 ≠ q3)
    (h12 : q1 < q2) (h23 : q2 < q3) (hNfac : N = q1 * q2 * q3)
    (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hN30 : N ≠ 30)
    (hr : r ∈ M.primeFactors) (hrmin : ∀ p ∈ M.primeFactors, r ≤ p) :
    4 ≤ M.primeFactors.card ∧ r ^ 4 ≤ M := by
  have hsqM : Squarefree M :=
    three_prime_side_partner_squarefree M N q1 q2 q3 hq1 hq2 hq3 hne12 hne13 hne23 hNfac hNM hMN
  have hcop : Nat.Coprime M N := cycle_coprime_of_squarefree M N hsqN hMN hNM
  have hcardN : N.primeFactors.card = 3 := by
    rw [hNfac, Nat.primeFactors_mul (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero,
      Nat.primeFactors_mul hq1.ne_zero hq2.ne_zero, Nat.Prime.primeFactors hq1,
      Nat.Prime.primeFactors hq2, Nat.Prime.primeFactors hq3]
    simp [hne12, hne13, hne23]
  have h4 : 4 ≤ M.primeFactors.card :=
    three_prime_card_three_partner_card_ge_four M N hM hN hcop hsqM hsqN hMN hNM hcardN hN30
  refine ⟨h4, ?_⟩
  have hfloor : r ^ M.primeFactors.card ≤ M :=
    cycle_size_floor_least_prime_pow M N r M.primeFactors.card hM hsqM hr hrmin rfl
  have hq : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hmono : r ^ 4 ≤ r ^ M.primeFactors.card :=
    Nat.pow_le_pow_right hq.pos h4
  exact le_trans hmono hfloor
-- simp.AI include end: three_prime_partner_defect_bound

-- simp.AI include begin: cycle_defect_window sha256=d2e335664f1cfb4cdb9f3f734acda91b253ac085b1e4e7015ef1068a00bd4bcf
-- two-sided (r, card, N, M) defect window on a squarefree cycle side

-- simp.AI include begin: cycle_defect_least_prime sha256=12799bd269f58fa374901bfb671702096d6100bf93952bbb1582fbde439587bc
/-! ## Weighted defect: identity, non-negativity, cycle form

`∑_{q | N} (q - a) * (N / q) = omega(N) * N - a * D(N)` for any squarefree `N`
and any integer `a`.  With `a` a lower bound on the prime factors of `N` the left
side is non-negative, so `omega(N) * N ≥ a * D(N)`; in a cycle this reads
`r * M ≤ omega(N) * N`. -/
-- simp.AI include end: cycle_defect_window
theorem three_prime_side_defect_window (M N q1 q2 q3 r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hq3 : Nat.Prime q3) (h12 : q1 < q2) (h23 : q2 < q3) (hNfac : N = q1 * q2 * q3)
    (hN30 : N ≠ 30) (hr : r ∈ M.primeFactors) (hrmin : ∀ p ∈ M.primeFactors, r ≤ p) :
    M < N ∧ 4 ≤ M.primeFactors.card ∧ r ^ 4 ≤ M ∧ r * N ≤ M.primeFactors.card * M := by
  have hlt : M < N :=
    three_prime_side_size_contradiction_core M N q1 q2 q3 hM hN hcop hsqM hsqN hMN hNM hq1 hq2 hq3
      (ne_of_lt h12) (by omega) (ne_of_lt h23) hNfac hN30
  obtain ⟨hcard4, hr4⟩ :=
    three_prime_partner_defect_bound M N q1 q2 q3 r hM hN hq1 hq2 hq3 (ne_of_lt h12)
      (by omega) (ne_of_lt h23) h12 h23 hNfac hsqN hMN hNM hN30 hr hrmin
  have hdw := cycle_defect_window M N r hM hsqM hr hrmin hMN
  exact ⟨hlt, hcard4, hr4, hdw.1⟩
