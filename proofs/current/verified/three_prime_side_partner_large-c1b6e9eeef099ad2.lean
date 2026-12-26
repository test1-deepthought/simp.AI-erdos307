import Mathlib

-- three_prime_side_partner_large: strict size separation for a card-3 cycle side

-- simp.AI include begin: three_prime_side_two_case sha256=bc7a41f8f0897c7562dedaaab3cdb12285c2bbdbc147876a1d43830a24b59fe3
-- three_prime_side_two_case: assembled below from the verified arithmetic core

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

-- simp.AI include begin: three_prime_two_case_arith sha256=52ded2f80d3c811b9bb601fcbdf958378e500fed43ad16cbcd004f2ab8b8604d
-- staging comment (dependencies are appended below)

-- simp.AI include begin: three_prime_deriv_lt_prod_sharp sha256=ad1521c0214aa76804ec2f61f0f1a1de982becb418fee6a9cb009f123dfb5b18
theorem three_prime_two_case_arith (q1 q2 q3 : ℕ) (hp1 : Nat.Prime q1) (hp2 : Nat.Prime q2)
    (hp3 : Nat.Prime q3) (h12 : q1 < q2) (h23 : q2 < q3) (hq1 : q1 = 2) :
    (q2 = 3 ∧ q3 = 5) ∨ q1 * q2 + q1 * q3 + q2 * q3 < q1 * q2 * q3 := by
  by_cases h30 : q1 * q2 * q3 = 30
  · left
    have h30' : 2 * (q2 * q3) = 30 := by
      calc 2 * (q2 * q3) = q1 * q2 * q3 := by rw [hq1]; ring
        _ = 30 := h30
    have h23' : q2 * q3 = 15 := by omega
    have hge3 : 3 ≤ q2 := by omega
    have hdvd : q2 ∣ 15 := ⟨q3, h23'.symm⟩
    have hdvd35 : q2 ∣ 3 * 5 := by simpa using hdvd
    rcases (hp2.dvd_mul).mp hdvd35 with h3 | h5
    · have hle3 : q2 ≤ 3 := Nat.le_of_dvd (by norm_num) h3
      have hq2 : q2 = 3 := by omega
      have hq3 : q3 = 5 := by rw [hq2] at h23'; omega
      exact ⟨hq2, hq3⟩
    · have hle5 : q2 ≤ 5 := Nat.le_of_dvd (by norm_num) h5
      have hq2 : q2 = 3 := by
        have hne4 : q2 ≠ 4 := by
          intro hh
          rw [hh] at hp2
          norm_num at hp2
        have hne5 : q2 ≠ 5 := by
          intro hh
          rw [hh] at h23'
          omega
        omega
      have hq3 : q3 = 5 := by rw [hq2] at h23'; omega
      exact ⟨hq2, hq3⟩
  · right
    exact three_prime_deriv_lt_prod_sharp q1 q2 q3 hp1 hp2 hp3 h12 h23 h30
-- simp.AI include end: three_prime_two_case_arith

-- simp.AI include begin: three_prime_side_deriv_eq_prod_core sha256=7554f3483bc0187f726d0082e4aab8c15a42c47b1bd5d2242790cf2f43e8f3a2
theorem three_prime_side_deriv_eq_prod_core (N q1 q2 q3 : ℕ) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hcardN : N.primeFactors.card = 3) (hp1 : Nat.Prime q1) (hp2 : Nat.Prime q2)
    (hp3 : Nat.Prime q3) (h12 : q1 < q2) (h23 : q2 < q3) (hNfac : N = q1 * q2 * q3) :
    (∑ q ∈ N.primeFactors, N / q) = q1 * q2 + q1 * q3 + q2 * q3 := by
  have hset : N.primeFactors = {q1, q2, q3} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      rw [hNfac] at hdvd
      rcases (hp.dvd_mul).mp hdvd with h12' | h3
      · rcases (hp.dvd_mul).mp h12' with h1 | h2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp1).mp h1)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp2).mp h2))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hp3).mp h3))
    · rintro (rfl | rfl | rfl)
      · exact ⟨hp1, by rw [hNfac]; exact ⟨q2 * q3, by ring⟩, by omega⟩
      · exact ⟨hp2, by rw [hNfac]; exact ⟨q1 * q3, by ring⟩, by omega⟩
      · exact ⟨hp3, by rw [hNfac]; exact ⟨q1 * q2, by ring⟩, by omega⟩
  have hne12 : q1 ≠ q2 := by omega
  have hne13 : q1 ≠ q3 := by omega
  have hne23 : q2 ≠ q3 := by omega
  rw [hset, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
    Finset.sum_singleton]
  have d1 : N / q1 = q2 * q3 := by
    have e : N = q1 * (q2 * q3) := by rw [hNfac]; ring
    rw [e]
    exact Nat.mul_div_cancel_left (q2 * q3) hp1.pos
  have d2 : N / q2 = q1 * q3 := by
    have e : N = q2 * (q1 * q3) := by rw [hNfac]; ring
    rw [e]
    exact Nat.mul_div_cancel_left (q1 * q3) hp2.pos
  have d3 : N / q3 = q1 * q2 := by
    have e : N = q3 * (q1 * q2) := by rw [hNfac]; ring
    rw [e]
    exact Nat.mul_div_cancel_left (q1 * q2) hp3.pos
  rw [d1, d2, d3]
  ring
-- simp.AI include end: three_prime_side_deriv_eq_prod_core

theorem three_prime_side_two_case (M N q1 q2 q3 : ℕ) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hcardN : N.primeFactors.card = 3) (hp1 : Nat.Prime q1) (hp2 : Nat.Prime q2)
    (hp3 : Nat.Prime q3) (h12 : q1 < q2) (h23 : q2 < q3) (hNfac : N = q1 * q2 * q3)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hq1 : q1 = 2) :
    (q2 = 3 ∧ q3 = 5) ∨ M < N := by
  have hcore := three_prime_side_deriv_eq_prod_core N q1 q2 q3 hN hsqN hcardN hp1 hp2 hp3
    h12 h23 hNfac
  have hM : M = q1 * q2 + q1 * q3 + q2 * q3 := by
    rw [← hNM, hcore]
  rcases three_prime_two_case_arith q1 q2 q3 hp1 hp2 hp3 h12 h23 hq1 with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [hM, hNfac]; exact h)
-- simp.AI include end: three_prime_side_two_case

-- simp.AI include begin: three_prime_side_deriv_eq_prod sha256=58bc5669c7d0f7edf5020a5d6ccf0e2d2ada886b84888cfe45ffd248a1c804e2
-- three_prime_side_deriv_eq_prod: assembled below from three_prime_side_deriv_eq_prod_core

-- simp.AI include begin: three_prime_side_deriv_eq_prod_core sha256=7554f3483bc0187f726d0082e4aab8c15a42c47b1bd5d2242790cf2f43e8f3a2
theorem three_prime_side_deriv_eq_prod (M N q1 q2 q3 : ℕ) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hcardN : N.primeFactors.card = 3) (hp1 : Nat.Prime q1) (hp2 : Nat.Prime q2)
    (hp3 : Nat.Prime q3) (h12 : q1 < q2) (h23 : q2 < q3) (hNfac : N = q1 * q2 * q3)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : M = q1 * q2 + q1 * q3 + q2 * q3 := by
  have hcore := three_prime_side_deriv_eq_prod_core N q1 q2 q3 hN hsqN hcardN hp1 hp2 hp3
    h12 h23 hNfac
  rw [← hNM, hcore]
-- simp.AI include end: three_prime_side_deriv_eq_prod

-- simp.AI include begin: no_cycle_with_excess_side_30 sha256=9f497dc5774cc7701743597d543222315fd3e7536e57655fc6394ffdcfe0e55a
theorem no_cycle_with_excess_side_30 (M N : ℕ) (hM : M = 30) (hN : 2 ≤ N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) : False := by
  subst hM
  have hpf30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
    have e : (30 : ℕ) = 2 * 3 * 5 := by norm_num
    rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      (by norm_num : Nat.Prime 2).primeFactors,
      (by norm_num : Nat.Prime 3).primeFactors,
      (by norm_num : Nat.Prime 5).primeFactors]
    norm_num
  rw [hpf30] at hMN
  norm_num at hMN
  have hN31 : N = 31 := hMN.symm
  rw [hN31, (by norm_num : Nat.Prime 31).primeFactors] at hNM
  norm_num at hNM
-- simp.AI include end: no_cycle_with_excess_side_30

theorem three_prime_side_partner_large (M N q1 q2 q3 : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 3) (hp1 : Nat.Prime q1) (hp2 : Nat.Prime q2)
    (hp3 : Nat.Prime q3) (h12 : q1 < q2) (h23 : q2 < q3) (hNfac : N = q1 * q2 * q3) :
    M < N := by
  have hprod := three_prime_side_deriv_eq_prod M N q1 q2 q3 hN hsqN hcardN hp1 hp2 hp3
    h12 h23 hNfac hNM
  rcases eq_or_lt_of_le hp1.two_le with h2 | h3
  · have hq1 : q1 = 2 := h2.symm
    rcases three_prime_side_two_case M N q1 q2 q3 hN hsqN hcardN hp1 hp2 hp3 h12 h23 hNfac
      hNM hq1 with hpair | hlt
    · obtain ⟨hq2, hq3⟩ := hpair
      have hN30 : N = 30 := by rw [hNfac, hq1, hq2, hq3]
      have hM31 : M = 31 := by rw [hprod, hq1, hq2, hq3]
      exact (no_cycle_with_excess_side_30 N M hN30 (by omega) hNM hMN).elim
    · exact hlt
  · have hq1 : 3 ≤ q1 := by omega
    have hq2ne : q2 ≠ 4 := by rintro rfl; norm_num at hp2
    have hq2 : 5 ≤ q2 := by omega
    have hq3ne : q3 ≠ 6 := by rintro rfl; norm_num at hp3
    have hq3 : 7 ≤ q3 := by omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, q1 = m + 1 := ⟨q1 - 1, by omega⟩
    have hm2 : 2 ≤ m := by omega
    have key : 3 * (q2 + q3) < 2 * q2 * q3 := by nlinarith [hq2, hq3]
    have h1 : 3 * (q1 * (q2 + q3)) < 2 * q1 * (q2 * q3) := by
      calc 3 * (q1 * (q2 + q3)) = q1 * (3 * (q2 + q3)) := by ring
        _ < q1 * (2 * q2 * q3) := Nat.mul_lt_mul_of_pos_left key hp1.pos
        _ = 2 * q1 * (q2 * q3) := by ring
    have hstep : 2 * q1 ≤ 3 * m := by rw [hm]; omega
    have h2' : 2 * q1 * (q2 * q3) ≤ 3 * m * (q2 * q3) := by
      calc 2 * q1 * (q2 * q3) = (2 * q1) * (q2 * q3) := by ring
        _ ≤ (3 * m) * (q2 * q3) := Nat.mul_le_mul_right _ hstep
        _ = 3 * m * (q2 * q3) := by ring
    have h3' : 3 * (q1 * (q2 + q3)) < 3 * (m * (q2 * q3)) := by
      calc 3 * (q1 * (q2 + q3)) < 2 * q1 * (q2 * q3) := h1
        _ ≤ 3 * m * (q2 * q3) := h2'
        _ = 3 * (m * (q2 * q3)) := by ring
    have h4' : q1 * (q2 + q3) < m * (q2 * q3) := by omega
    have hb : m * (q2 * q3) + q2 * q3 = q1 * q2 * q3 := by rw [hm]; ring
    have hlt2 : q1 * (q2 + q3) + q2 * q3 < q1 * q2 * q3 := by omega
    calc M = q1 * q2 + q1 * q3 + q2 * q3 := hprod
      _ = q1 * (q2 + q3) + q2 * q3 := by ring
      _ < q1 * q2 * q3 := hlt2
      _ = N := by rw [hNfac]
