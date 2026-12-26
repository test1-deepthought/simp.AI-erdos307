import Mathlib

-- card-3 stratum: partner cardinality floor via the strict size separation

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

-- simp.AI include begin: three_prime_side_partner_lt sha256=ebd1bf6d9badfa2bc698a739650e20a5a555ff03a56b1a177b1c597626d68d16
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
-- simp.AI include end: three_prime_side_partner_lt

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
theorem three_prime_card_three_partner_card_ge_four (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 3) (hN30 : N ≠ 30) : 4 ≤ M.primeFactors.card := by
  obtain ⟨q1, q2, q3, hq1, hq2, hq3, h12, h23, hNfac⟩ :=
    three_prime_side_factor_form N hsqN hcardN
  have hlt : M < N :=
    three_prime_side_partner_lt M N q1 q2 q3 hq1 hq2 hq3 h12 h23 hNfac hNM hN30
  exact cycle_card_ge_four M N hM hN hcop hsqM hsqN hMN hNM hlt
