import Mathlib

-- simp.AI include begin: two_element_side_max_is_larger_prime sha256=c6563b0fdb135db4e4fb962c9912462071b02f623a4723cedba126e98848d5d7
-- simp.AI include begin: cycle_two_element_side sha256=7c0a98c8ffb99429584658551ba628bca2ad37100946f224981b8e60348f926f
theorem cycle_two_element_side (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hcard : N.primeFactors.card = 2) :
    ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 ≠ q2 ∧ N = q1 * q2 ∧ M = q1 + q2 := by
  obtain ⟨q1, q2, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hq1mem : q1 ∈ N.primeFactors := by rw [hset]; simp
  have hq2mem : q2 ∈ N.primeFactors := by rw [hset]; simp
  have hq1 : Nat.Prime q1 := Nat.prime_of_mem_primeFactors hq1mem
  have hq2 : Nat.Prime q2 := Nat.prime_of_mem_primeFactors hq2mem
  have hprod : N = q1 * q2 := by
    have h := Nat.prod_primeFactors_of_squarefree hsq
    rw [hset, Finset.prod_pair hne] at h
    simpa using h.symm
  have hdiv1 : N / q1 = q2 := by
    rw [hprod, Nat.mul_div_cancel_left q2 hq1.pos]
  have hdiv2 : N / q2 = q1 := by
    rw [hprod, mul_comm, Nat.mul_div_cancel_left q1 hq2.pos]
  have hsum : (∑ r ∈ N.primeFactors, N / r) = q1 + q2 := by
    rw [hset, Finset.sum_pair hne, hdiv1, hdiv2, add_comm]
  exact ⟨q1, q2, hq1, hq2, hne, hprod, by rw [← hsum]; exact hNM.symm⟩
-- simp.AI include end: cycle_two_element_side

-- simp.AI include begin: two_element_side_union_max_in_N sha256=f63f982b28e7d1dccf0d304ee4b87e4738f476776047ef33aaff45194559a11d
-- simp.AI include begin: no_two_element_side_cycle_max_other sha256=7e636cee7dda316ccf7a82a299a7180d255827985299aa59306bffe758ed64a8
-- simp.AI include begin: one_set_oriented_elim_card_le_two sha256=61d2c312beb9e7db634d1412fafbd242b8f30d4264b9bda382128cf7f24baa57
-- simp.AI include begin: swap_reduced_reciprocal_forms sha256=162dd122cfbc116b643b26dd6456032af129c1f6d1674d6b0ad839ff02ea8ed6
open Finset

theorem not_dvd_sum_erase_prod (P : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hr : r ∈ P) :
    ¬ r ∣ ∑ p ∈ P, ∏ q ∈ P.erase p, q := by
  classical
  have hrp : Nat.Prime r := hP r hr
  have ndvd : ∀ (S : Finset ℕ), (∀ q ∈ S, ¬ r ∣ q) → ¬ r ∣ ∏ q ∈ S, q := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        simp only [Finset.prod_empty]
        intro h
        exact hrp.ne_one (Nat.dvd_one.mp h)
    | insert a S ha ih =>
        intro hq h
        rw [Finset.prod_insert ha] at h
        rcases (Nat.Prime.dvd_mul hrp).mp h with h1 | h2
        · exact hq a (Finset.mem_insert_self a S) h1
        · exact ih (fun q hq' => hq q (Finset.mem_insert_of_mem hq')) h2
  have hMr : ¬ r ∣ ∏ q ∈ P.erase r, q := by
    apply ndvd
    intro q hq hdq
    obtain ⟨hqr, hqP⟩ := Finset.mem_erase.mp hq
    rcases (Nat.dvd_prime (hP q hqP)).mp hdq with h1 | h2
    · exact hrp.ne_one h1
    · exact hqr h2.symm
  intro hdvd
  rw [← Finset.add_sum_erase P (f := fun p => ∏ q ∈ P.erase p, q) hr] at hdvd
  have hsumdvd : r ∣ ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q := by
    apply Finset.dvd_sum
    intro p hp
    obtain ⟨hpr, hpP⟩ := Finset.mem_erase.mp hp
    exact Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_erase.mpr ⟨Ne.symm hpr, hr⟩)
  have hsub : r ∣ (∏ q ∈ P.erase r, q + ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q)
      - ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q := Nat.dvd_sub hdvd hsumdvd
  have heq : (∏ q ∈ P.erase r, q + ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q)
      - ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q = ∏ q ∈ P.erase r, q := by omega
  rw [heq] at hsub
  exact hMr hsub

theorem recip_sum_common_denominator (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty) :
    (∑ p ∈ P, (p : ℚ)⁻¹)
      = ((∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) : ℚ) / ((∏ p ∈ P, p : ℕ) : ℚ) := by
  classical
  have hDpos : 0 < (∏ p ∈ P, p : ℕ) :=
    Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hDne : (((∏ p ∈ P, p : ℕ)) : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hterm : ∀ p ∈ P, (p : ℚ)⁻¹
      = ((∏ q ∈ P.erase p, q : ℕ) : ℚ) / ((∏ q ∈ P, q : ℕ) : ℚ) := by
    intro p hp
    have hmul : p * ∏ q ∈ P.erase p, q = ∏ q ∈ P, q := Finset.mul_prod_erase P id hp
    have hcast : (p : ℚ) * ((∏ q ∈ P.erase p, q : ℕ) : ℚ) = ((∏ q ∈ P, q : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, hmul]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
    rw [eq_div_iff hDne, ← hcast, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
  calc (∑ x ∈ P, (x : ℚ)⁻¹)
      = ∑ x ∈ P, ((∏ q ∈ P.erase x, q : ℕ) : ℚ) / ((∏ p ∈ P, p : ℕ) : ℚ) :=
        Finset.sum_congr rfl hterm
    _ = (∑ x ∈ P, ((∏ q ∈ P.erase x, q : ℕ) : ℚ)) / ((∏ p ∈ P, p : ℕ) : ℚ) :=
        (Finset.sum_div P (fun x => ((∏ q ∈ P.erase x, q : ℕ) : ℚ))
          ((∏ p ∈ P, p : ℕ) : ℚ)).symm
    _ = ((∑ x ∈ P, ∏ q ∈ P.erase x, q : ℕ) : ℚ) / ((∏ p ∈ P, p : ℕ) : ℚ) := by
        rw [Nat.cast_sum]

theorem recip_sum_denom_padic_clean (P : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hr : r ∈ P) (a b : ℕ) (hb : b ≠ 0) (hab : Nat.Coprime a b)
    (hrep : (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b) :
    r ∣ b ∧ ¬ r ∣ a := by
  classical
  have hrp : Nat.Prime r := hP r hr
  have hPne : P.Nonempty := ⟨r, hr⟩
  have hBpos : 0 < (∏ p ∈ P, p : ℕ) := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hBne : ((∏ p ∈ P, p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hBpos.ne'
  have hsum := recip_sum_common_denominator P hP hPne
  have hAne : ¬ r ∣ (∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) := not_dvd_sum_erase_prod P r hP hr
  have hfrac : ((∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) : ℚ) / ((∏ p ∈ P, p : ℕ) : ℚ)
      = (a : ℚ) / b := by
    rw [← hsum]; exact hrep
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hcross : ((∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) : ℚ) * b
      = (a : ℚ) * ((∏ p ∈ P, p : ℕ) : ℚ) := by
    have h := hfrac
    field_simp at h
    exact h.trans (mul_comm (((∏ q ∈ P, q : ℕ) : ℚ)) (a : ℚ))
  have hnat : (∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) * b = a * (∏ p ∈ P, p : ℕ) := by
    exact_mod_cast hcross
  have hrB : r ∣ (∏ p ∈ P, p : ℕ) := Finset.dvd_prod_of_mem (fun x => x) hr
  have hrdvd : r ∣ (∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) * b := by
    rw [hnat]; exact dvd_mul_of_dvd_right hrB a
  have hrb : r ∣ b := by
    rcases (Nat.Prime.dvd_mul hrp).mp hrdvd with h | h
    · exact absurd h hAne
    · exact h
  refine ⟨hrb, ?_⟩
  intro hra
  have hg : r ∣ Nat.gcd a b := Nat.dvd_gcd hra hrb
  rw [hab] at hg
  exact hrp.ne_one (Nat.dvd_one.mp hg)

theorem swap_reduced_reciprocal_forms (P Q : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hrP : r ∈ P) (hrQ : r ∉ Q)
    (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ Nat.Coprime a c ∧ r ∣ a ∧ ¬ r ∣ c ∧
      (∑ p ∈ P, (p : ℚ)⁻¹) = (c : ℚ) / a ∧ (∑ q ∈ Q, (q : ℚ)⁻¹) = (a : ℚ) / c := by
  set S : ℚ := ∑ p ∈ P, (p : ℚ)⁻¹ with hS
  set T : ℚ := ∑ q ∈ Q, (q : ℚ)⁻¹ with hT
  have hSpos : 0 < S := by
    rw [hS]
    refine Finset.sum_pos (fun p hp => ?_) ⟨r, hrP⟩
    have hp0 : (0 : ℚ) < (p : ℚ) := by
      have hpp : (0 : ℕ) < p := (hP p hp).pos
      exact_mod_cast hpp
    exact inv_pos.mpr hp0
  have hprod' : S * T = 1 := by
    rw [hS, hT]; exact hprod
  have hnumpos : 0 < S.num := Rat.num_pos.mpr hSpos
  have hcast : ((S.num.natAbs : ℕ) : ℚ) = (S.num : ℚ) := by
    have h1 : ((S.num.natAbs : ℕ) : ℤ) = S.num := Int.natAbs_of_nonneg (le_of_lt hnumpos)
    have h2 := congrArg (fun z : ℤ => (z : ℚ)) h1
    simpa using h2
  have hrep : (∑ p ∈ P, (p : ℚ)⁻¹) = ((S.num.natAbs : ℕ) : ℚ) / ((S.den : ℕ) : ℚ) := by
    rw [hcast, Rat.num_div_den, hS]
  have hpad : r ∣ S.den ∧ ¬ r ∣ S.num.natAbs :=
    recip_sum_denom_padic_clean P r hP hrP S.num.natAbs S.den (Rat.den_nz S) (Rat.reduced S) hrep
  refine ⟨S.den, S.num.natAbs, Rat.den_pos S, ?_, ?_, hpad.1, hpad.2, hrep, ?_⟩
  · have hpos_q : (0 : ℚ) < ((S.num.natAbs : ℕ) : ℚ) := by
      rw [hcast]; exact_mod_cast hnumpos
    exact_mod_cast hpos_q
  · exact (Rat.reduced S).symm
  · have hSred : S = ((S.num.natAbs : ℕ) : ℚ) / ((S.den : ℕ) : ℚ) := by
      rw [hcast, Rat.num_div_den]
    have hTinv : T = S⁻¹ := eq_inv_of_mul_eq_one_right hprod'
    calc (∑ q ∈ Q, (q : ℚ)⁻¹) = T := by rw [hT]
      _ = S⁻¹ := hTinv
      _ = (S.den : ℚ) / (S.num.natAbs : ℚ) := by
            conv_lhs => rw [hSred]
            rw [inv_div]
-- simp.AI include end: swap_reduced_reciprocal_forms

-- simp.AI include begin: coprime_cross_eq_self sha256=ca41d0fd8b845437777d04e90d7563ffff1e2c1d37ffe1ac6e7df4f7aa9cc023
theorem coprime_cross_eq_self (a b c d : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d) (h : a * c = b * d) : a = d ∧ b = c := by
  have had : a ∣ d := by
    have h1 : a ∣ b * d := by rw [← h]; exact ⟨c, rfl⟩
    exact hab.dvd_of_dvd_mul_left h1
  obtain ⟨k, hk⟩ := had
  have hc_eq : c = b * k := by
    have h2 : a * c = a * (b * k) := by rw [h, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) h2
  have hkc : k ∣ c := ⟨b, by rw [hc_eq]; ring⟩
  have hkd : k ∣ d := ⟨a, by rw [hk]; ring⟩
  have hk1 : k = 1 := by
    have : k ∣ Nat.gcd c d := Nat.dvd_gcd hkc hkd
    rw [hcd.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  subst hk1
  simp only [Nat.mul_one] at hk hc_eq
  exact ⟨hk.symm, hc_eq.symm⟩
-- simp.AI include end: coprime_cross_eq_self

theorem one_set_oriented_elim_card_le_two (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (r : ℕ) (hrP : r ∈ P) (hrQ : r ∉ Q)
    (hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r)
    (hcard : Q.card ≤ 2) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1 := by
  intro hprod
  have hmaxP : ∀ s ∈ P, s ≤ r := fun s hs => hmax s (Or.inl hs)
  have hmaxQ : ∀ s ∈ Q, s ≤ r := fun s hs => hmax s (Or.inr hs)
  obtain ⟨a, c, hapos, hcpos, hgcd, hra, hrnc, hS, hT⟩ :=
    swap_reduced_reciprocal_forms P Q r hP hQ hrP hrQ hmaxP hmaxQ hprod
  have hrprime : Nat.Prime r := hP r hrP
  have hrgt : ∀ q ∈ Q, q < r := by
    intro q hq
    have hle := hmaxQ q hq
    have hne : q ≠ r := fun h => hrQ (h ▸ hq)
    omega
  have hQcases : Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2 := by omega
  rcases hQcases with h0 | h1 | h2
  · have hQ0 : Q = ∅ := Finset.card_eq_zero.mp h0
    rw [hQ0, Finset.sum_empty, mul_zero] at hprod
    exact zero_ne_one hprod
  · obtain ⟨q, hQeq⟩ := Finset.card_eq_one.mp h1
    have hqprime : Nat.Prime q := by
      have : q ∈ Q := by rw [hQeq]; simp
      exact hQ q this
    have hTq : (a : ℚ) / (c : ℚ) = (q : ℚ)⁻¹ := by
      rw [← hT, hQeq]; simp
    have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hcpos.ne'
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hqprime.ne_zero
    have hcrossn : a * q = c := by
      have h := hTq
      rw [show (q : ℚ)⁻¹ = 1 / (q : ℚ) from (one_div (q : ℚ)).symm] at h
      have h2 : (a : ℚ) * (q : ℚ) = 1 * (c : ℚ) := (div_eq_div_iff hc0 hq0).mp h
      have h3 : (a : ℚ) * (q : ℚ) = (c : ℚ) := by simpa using h2
      exact_mod_cast h3
    have hadvd : a ∣ c := ⟨q, hcrossn.symm⟩
    have hameq : a = 1 := by
      have hg1 : Nat.gcd a c = a := Nat.gcd_eq_left hadvd
      rw [← hg1]; exact hgcd
    have hr1 : r ∣ 1 := by rw [← hameq]; exact hra
    exact hrprime.not_dvd_one hr1
  · obtain ⟨q1, q2, hne, hQeq⟩ := Finset.card_eq_two.mp h2
    have hq1Q : q1 ∈ Q := by rw [hQeq]; simp
    have hq2Q : q2 ∈ Q := by rw [hQeq]; simp
    have hq1p : Nat.Prime q1 := hQ q1 hq1Q
    have hq2p : Nat.Prime q2 := hQ q2 hq2Q
    have hq1r : q1 < r := hrgt q1 hq1Q
    have hq2r : q2 < r := hrgt q2 hq2Q
    have hsumQ : (∑ x ∈ Q, (x : ℚ)⁻¹) = ((q1 + q2 : ℕ) : ℚ) / ((q1 * q2 : ℕ) : ℚ) := by
      rw [hQeq, Finset.sum_pair hne]
      have hq1z : (q1 : ℚ) ≠ 0 := by exact_mod_cast hq1p.ne_zero
      have hq2z : (q2 : ℚ) ≠ 0 := by exact_mod_cast hq2p.ne_zero
      push_cast
      field_simp
      ring
    have hTfrac : (a : ℚ) / (c : ℚ) = ((q1 + q2 : ℕ) : ℚ) / ((q1 * q2 : ℕ) : ℚ) := by
      rw [← hT, hsumQ]
    have hgcdQ : Nat.Coprime (q1 + q2) (q1 * q2) := by
      have hq1nd : ¬ q1 ∣ q1 + q2 := by
        intro hh
        have hq : q1 ∣ q2 := by
          have h2 := Nat.dvd_sub hh (dvd_refl q1)
          simpa using h2
        rcases (Nat.dvd_prime hq2p).mp hq with h1' | h2'
        · exact hq1p.ne_one h1'
        · exact hne h2'
      have hq2nd : ¬ q2 ∣ q1 + q2 := by
        intro hh
        have hq : q2 ∣ q1 := by
          have h2 := Nat.dvd_sub hh (dvd_refl q2)
          simpa using h2
        rcases (Nat.dvd_prime hq1p).mp hq with h1' | h2'
        · exact hq2p.ne_one h1'
        · exact hne h2'.symm
      have hc1 : Nat.Coprime (q1 + q2) q1 :=
        ((Nat.Prime.coprime_iff_not_dvd hq1p).mpr hq1nd).symm
      have hc2' : Nat.Coprime (q1 + q2) q2 :=
        ((Nat.Prime.coprime_iff_not_dvd hq2p).mpr hq2nd).symm
      exact hc1.mul_right hc2'
    have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hcpos.ne'
    have hq12z : ((q1 * q2 : ℕ) : ℚ) ≠ 0 := by
      have : (q1 * q2 : ℕ) ≠ 0 := Nat.mul_ne_zero hq1p.ne_zero hq2p.ne_zero
      exact_mod_cast this
    have hcrossAC_q : (a : ℚ) * ((q1 * q2 : ℕ) : ℚ) = (c : ℚ) * ((q1 + q2 : ℕ) : ℚ) := by
      have hh := hTfrac
      rw [div_eq_div_iff hc0 hq12z] at hh
      rw [mul_comm ((q1 + q2 : ℕ) : ℚ) (c : ℚ)] at hh
      exact hh
    have hcrossAC : a * (q1 * q2) = c * (q1 + q2) := by
      exact_mod_cast hcrossAC_q
    obtain ⟨haeq, hceq⟩ :=
      coprime_cross_eq_self a c (q1 * q2) (q1 + q2)
        hapos.ne' hcpos.ne'
        (Nat.mul_ne_zero hq1p.ne_zero hq2p.ne_zero)
        (by have := hq1p.two_le; omega)
        hgcd hgcdQ.symm hcrossAC
    have hrdiv : r ∣ q1 + q2 := by rw [← haeq]; exact hra
    obtain ⟨t, ht⟩ := hrdiv
    have hrqsum : q1 + q2 = r := by
      have hlt : q1 + q2 < 2 * r := by omega
      have htpos : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h0' | hp'
        · rw [h0', mul_zero] at ht; omega
        · exact hp'
      have htlt : t < 2 := by nlinarith [hrprime.pos, ht, hlt]
      have ht1 : t = 1 := by omega
      rw [ht, ht1, mul_one]
    have hone2 : q1 = 2 ∨ q2 = 2 := by
      by_contra hh
      rw [not_or] at hh
      obtain ⟨h1', h2'⟩ := hh
      have hodd1 : Odd q1 := hq1p.odd_of_ne_two h1'
      obtain ⟨k1, hk1⟩ := hodd1
      have hodd2 : Odd q2 := hq2p.odd_of_ne_two h2'
      obtain ⟨k2, hk2⟩ := hodd2
      have h2dvd : 2 ∣ r := by
        rw [← hrqsum]
        exact ⟨k1 + k2 + 1, by omega⟩
      rcases (Nat.dvd_prime hrprime).mp h2dvd with h21 | h2eq
      · norm_num at h21
      · have hlt2 : 2 < r := by have := hq2p.two_le; omega
        omega
    have core : ∀ (q : ℕ), Nat.Prime q → c = 2 * q → r = q + 2 → False := by
      intro q hq hc2 hrq2
      have ha_eq_r : a = r := by rw [haeq, hrqsum]
      have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hrprime.ne_zero
      have hsplit : (∑ p ∈ P.erase r, (p : ℚ)⁻¹) = ((c - 1 : ℕ) : ℚ) / (r : ℚ) := by
        have hadd : (∑ p ∈ P, (p : ℚ)⁻¹) = (r : ℚ)⁻¹ + ∑ p ∈ P.erase r, (p : ℚ)⁻¹ := by
          rw [Finset.add_sum_erase P (f := fun p => (p : ℚ)⁻¹) hrP]
        have h1s : (∑ p ∈ P.erase r, (p : ℚ)⁻¹) = (∑ p ∈ P, (p : ℚ)⁻¹) - (r : ℚ)⁻¹ := by
          rw [hadd]; ring
        have hcge1 : (1 : ℕ) ≤ c := by omega
        have hc_cast : ((c - 1 : ℕ) : ℚ) = (c : ℚ) - 1 := by
          rw [Nat.cast_sub hcge1]; norm_num
        rw [h1s, hS, ha_eq_r, hc_cast]
        field_simp
      by_cases hP'ne : (P.erase r).Nonempty
      · have hP'primes : ∀ p ∈ P.erase r, Nat.Prime p :=
          fun p hp => hP p (Finset.mem_erase.mp hp).2
        have hP'lt : ∀ p ∈ P.erase r, p < r := by
          intro p hp
          obtain ⟨hpr, hpP⟩ := Finset.mem_erase.mp hp
          have hle := hmaxP p hpP
          omega
        have hD'r : ¬ r ∣ ∏ p ∈ P.erase r, p := by
          have main_dvd : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, p ≠ r) →
              ¬ r ∣ ∏ p ∈ S, p := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
                intro _ _
                simp only [Finset.prod_empty]
                intro hh
                exact hrprime.ne_one (Nat.dvd_one.mp hh)
            | insert aa S ha ih =>
                intro hS' hne' hh
                rw [Finset.prod_insert ha] at hh
                rcases (Nat.Prime.dvd_mul hrprime).mp hh with hd1 | hd2
                · have hpa : Nat.Prime aa := hS' aa (Finset.mem_insert_self aa S)
                  rcases (Nat.dvd_prime hpa).mp hd1 with h11 | h12
                  · exact hrprime.ne_one h11
                  · exact hne' aa (Finset.mem_insert_self aa S) h12.symm
                · exact ih (fun p hp => hS' p (Finset.mem_insert_of_mem hp))
                      (fun p hp => hne' p (Finset.mem_insert_of_mem hp)) hd2
          exact main_dvd (P.erase r) hP'primes (fun p hp => (Finset.mem_erase.mp hp).1)
        have hcommon := recip_sum_common_denominator (P.erase r) hP'primes hP'ne
        have hD'0 : ((∏ p ∈ P.erase r, p : ℕ) : ℚ) ≠ 0 := by
          have hpos' : (0 : ℕ) < ∏ p ∈ P.erase r, p :=
            Finset.prod_pos (fun p hp => (hP'primes p hp).pos)
          exact_mod_cast hpos'.ne'
        have hEq : ((∑ p ∈ P.erase r, ∏ q ∈ (P.erase r).erase p, q : ℕ) : ℚ)
            / ((∏ p ∈ P.erase r, p : ℕ) : ℚ) = ((c - 1 : ℕ) : ℚ) / (r : ℚ) := by
          rw [← hcommon]; exact hsplit
        have hcrossr : ((∑ p ∈ P.erase r, ∏ q ∈ (P.erase r).erase p, q : ℕ) : ℚ) * (r : ℚ)
            = ((c - 1 : ℕ) : ℚ) * ((∏ p ∈ P.erase r, p : ℕ) : ℚ) :=
          (div_eq_div_iff hD'0 hr0).mp hEq
        have hcrossnat : (∑ p ∈ P.erase r, ∏ q ∈ (P.erase r).erase p, q : ℕ) * r
            = (c - 1) * (∏ p ∈ P.erase r, p) := by
          exact_mod_cast hcrossr
        have hrc1 : r ∣ (c - 1) := by
          have h1d : r ∣ (∑ p ∈ P.erase r, ∏ q ∈ (P.erase r).erase p, q : ℕ) * r :=
            ⟨_, by ring⟩
          rw [hcrossnat] at h1d
          exact ((Nat.Prime.dvd_mul hrprime).mp h1d).resolve_right hD'r
        have hc1eq : c - 1 = 2 * q - 1 := by rw [hc2]
        have hr5' : r ∣ 5 := by
          have hA : r ∣ 2 * (q + 2) := ⟨2, by rw [← hrq2]; ring⟩
          have hB : r ∣ 2 * q - 1 := by rw [← hc1eq]; exact hrc1
          have hsub := Nat.dvd_sub hA hB
          have heq : 2 * (q + 2) - (2 * q - 1) = 5 := by omega
          rwa [heq] at hsub
        have hr5 : r = 5 := by
          have h5p : Nat.Prime 5 := by norm_num
          rcases (Nat.dvd_prime h5p).mp hr5' with h1' | h2'
          · exact (hrprime.ne_one h1').elim
          · exact h2'
        have hq3 : q = 3 := by omega
        have hsum1 : (∑ p ∈ P.erase r, (p : ℚ)⁻¹) = 1 := by
          rw [hsplit, hc2, hq3, hr5]; norm_num
        have hsubP' : ∀ p ∈ P.erase r, p = 2 ∨ p = 3 := by
          intro p hp
          have hpP := (Finset.mem_erase.mp hp).2
          have hpp := hP p hpP
          have hplt := hP'lt p hp
          rw [hr5] at hplt
          have hp2 := hpp.two_le
          interval_cases p
          · left; rfl
          · right; rfl
          · exact absurd hpp (by norm_num)
        have hsubs : (P.erase r) ⊆ ({2, 3} : Finset ℕ) := by
          intro p hp
          rcases hsubP' p hp with hh | hh <;> rw [hh] <;> simp
        have hle : (∑ p ∈ P.erase r, (p : ℚ)⁻¹) ≤ ∑ p ∈ ({2, 3} : Finset ℕ), (p : ℚ)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsubs
          intro p hp hp2; positivity
        have hR : (∑ p ∈ ({2, 3} : Finset ℕ), (p : ℚ)⁻¹) = 5 / 6 := by
          rw [Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)]; norm_num
        rw [hsum1, hR] at hle
        exact absurd hle (by norm_num)
      · have hempty : P.erase r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP'ne
        have hzero : (0 : ℚ) = ((c - 1 : ℕ) : ℚ) / (r : ℚ) := by
          rw [← hsplit, hempty, Finset.sum_empty]
        have hpos : (0 : ℚ) < ((c - 1 : ℕ) : ℚ) / (r : ℚ) := by
          apply div_pos
          · have : (0 : ℕ) < c - 1 := by rw [hc2]; have := hq.two_le; omega
            exact_mod_cast this
          · exact_mod_cast hrprime.pos
        rw [← hzero] at hpos
        exact (lt_irrefl (0 : ℚ)) hpos
    rcases hone2 with hq1e | hq2e
    · exact core q2 hq2p (by rw [hceq, hq1e]) (by rw [← hrqsum, hq1e]; ring)
    · exact core q1 hq1p (by rw [hceq, hq2e]; ring) (by rw [← hrqsum, hq2e])
-- simp.AI include end: one_set_oriented_elim_card_le_two

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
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
-- simp.AI include end: inv_sum_eq_div

theorem no_two_element_side_cycle_max_other (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2) (r : ℕ) (hrM : r ∈ M.primeFactors) (hrN : r ∉ N.primeFactors) (hmax : ∀ s, (s ∈ M.primeFactors ∨ s ∈ N.primeFactors) → s ≤ r) : False := by
  have hP : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hQ : ∀ q ∈ N.primeFactors, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hSM : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / (M : ℚ) := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hSN : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (M : ℚ) / (N : ℚ) := by
    rw [inv_sum_eq_div N hN hsqN, hNM]
  have hprod : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = 1 := by
    rw [hSM, hSN]
    have hMz : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hNz : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
  have hcardle : N.primeFactors.card ≤ 2 := by omega
  exact one_set_oriented_elim_card_le_two M.primeFactors N.primeFactors hP hQ r hrM hrN hmax hcardle hprod
-- simp.AI include end: no_two_element_side_cycle_max_other

theorem two_element_side_union_max_in_N (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2) : ∃ q ∈ N.primeFactors, (∀ p ∈ M.primeFactors, p < q) ∧ (∀ s ∈ N.primeFactors, s ≤ q) := by
  have hne : N.primeFactors.Nonempty := by
    apply Finset.card_pos.mp
    omega
  have hU : (M.primeFactors ∪ N.primeFactors).Nonempty :=
    Finset.Nonempty.mono Finset.subset_union_right hne
  set r := (M.primeFactors ∪ N.primeFactors).max' hU with hrdef
  have hr_mem : r ∈ M.primeFactors ∪ N.primeFactors := Finset.max'_mem _ hU
  have hr_max : ∀ s ∈ M.primeFactors ∪ N.primeFactors, s ≤ r := fun s hs => Finset.le_max' _ s hs
  have hr_notM : r ∉ M.primeFactors := by
    intro hrM
    have hr_notN : r ∉ N.primeFactors := by
      intro hrN
      have hdvdM : r ∣ M := Nat.dvd_of_mem_primeFactors hrM
      have hdvdN : r ∣ N := Nat.dvd_of_mem_primeFactors hrN
      have hdvdg : r ∣ Nat.gcd M N := Nat.dvd_gcd hdvdM hdvdN
      have hg1 : Nat.gcd M N = 1 := hcop
      rw [hg1] at hdvdg
      have hr1 : r = 1 := Nat.dvd_one.mp hdvdg
      have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hrM
      have := hrprime.two_le
      omega
    exact no_two_element_side_cycle_max_other M N hM hN hsqM hsqN hMN hNM hcardN r hrM hr_notN
      (fun s hs => hr_max s (Finset.mem_union.mpr hs))
  have hr_memN : r ∈ N.primeFactors := by
    rcases Finset.mem_union.mp hr_mem with h | h
    · exact absurd h hr_notM
    · exact h
  refine ⟨r, hr_memN, ?_, ?_⟩
  · intro p hp
    have hle : p ≤ r := hr_max p (Finset.mem_union.mpr (Or.inl hp))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      exact hr_notM (heq ▸ hp)
  · intro s hs
    exact hr_max s (Finset.mem_union.mpr (Or.inr hs))
-- simp.AI include end: two_element_side_union_max_in_N

theorem two_element_side_max_is_larger_prime (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2) : ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 < q2 ∧ N = q1 * q2 ∧ M = q1 + q2 ∧ (∀ p ∈ M.primeFactors, p < q2) := by
  obtain ⟨q1, q2, hq1, hq2, hne, hNfac, hMfac⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcardN
  obtain ⟨q, hqN, hdomM, hdomN⟩ :=
    two_element_side_union_max_in_N M N hM hN hcop hsqM hsqN hMN hNM hcardN
  have hN0 : N ≠ 0 := by omega
  have hq1mem : q1 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq1, ⟨q2, hNfac⟩, hN0⟩
  have hq2mem : q2 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq2, ⟨q1, by rw [hNfac]; ring⟩, hN0⟩
  have hqN' : q ∣ q1 * q2 := by
    rw [← hNfac]; exact Nat.dvd_of_mem_primeFactors hqN
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqN
  have hq_cases : q = q1 ∨ q = q2 := by
    rcases (Nat.Prime.dvd_mul hqprime).mp hqN' with h | h
    · left
      rcases (Nat.dvd_prime hq1).mp h with h1 | h1
      · exfalso; have := hqprime.two_le; omega
      · exact h1
    · right
      rcases (Nat.dvd_prime hq2).mp h with h1 | h1
      · exfalso; have := hqprime.two_le; omega
      · exact h1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨q1, q2, hq1, hq2, hlt, hNfac, hMfac, ?_⟩
    have hq2le : q2 ≤ q := hdomN q2 hq2mem
    have hqeq : q = q2 := by
      rcases hq_cases with h1 | h2
      · subst h1; omega
      · exact h2
    intro p hp
    have := hdomM p hp
    omega
  · refine ⟨q2, q1, hq2, hq1, hgt, ?_, ?_, ?_⟩
    · rw [Nat.mul_comm]; exact hNfac
    · rw [Nat.add_comm]; exact hMfac
    · have hq1le : q1 ≤ q := hdomN q1 hq1mem
      have hqeq : q = q1 := by
        rcases hq_cases with h1 | h2
        · exact h1
        · subst h2; omega
      intro p hp
      have := hdomM p hp
      omega
-- simp.AI include end: two_element_side_max_is_larger_prime

-- simp.AI include begin: card_ge_sixteen_of_two_element_side sha256=7b3c63f96f3f97c6dfd3732d91266c5855a5510c02eefc4e8eae0ddc20992a10
-- simp.AI include begin: no_two_element_side_card_le_fifteen sha256=0b2842040ae2a7e58ebbfde27437800d11a8fa2c5cb77af1d20f12ca8cc6bfcf
-- simp.AI include begin: cycle_two_element_side sha256=7c0a98c8ffb99429584658551ba628bca2ad37100946f224981b8e60348f926f
theorem sum_inv_le_nth (r : ℕ → Prop) [DecidablePred r] (hinf : (Set.ofPred r).Infinite)
    (hpos : ∀ x, r x → 0 < x) :
    ∀ (n : ℕ) (T : Finset ℕ), T.card = n → (∀ p ∈ T, r p) →
      ∑ p ∈ T, (p : ℚ)⁻¹ ≤ ∑ i ∈ Finset.range n, ((Nat.nth r i : ℕ) : ℚ)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hcard hT
    by_cases hTne : T.Nonempty
    · set m := T.max' hTne with hmdef
      have hmT : m ∈ T := Finset.max'_mem T hTne
      have hrm : r m := hT m hmT
      have hle : ∀ x ∈ T, x ≤ m := fun x hx => Finset.le_max' T x hx
      have hsub : T ⊆ (Finset.range (m + 1)).filter r := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (hle x hx), hT x hx⟩
      have hcardle : T.card ≤ Nat.count r (m + 1) := by
        have h1 := Finset.card_le_card hsub
        have h2 : ((Finset.range (m + 1)).filter r).card = Nat.count r (m + 1) := by
          rw [Nat.count_eq_card_filter_range]
        rw [h2] at h1
        exact h1
      have hcount : Nat.count r (m + 1) = Nat.count r m + 1 :=
        Nat.count_succ_eq_succ_count hrm
      have hcardpos : 0 < n := by rw [← hcard]; exact Finset.card_pos.mpr hTne
      have hn1 : n - 1 ≤ Nat.count r m := by
        have hh := hcardle
        rw [hcard, hcount] at hh
        omega
      have hnth_le : Nat.nth r (n - 1) ≤ m := by
        have h0 : Nat.nth r (Nat.count r m) = m := Nat.nth_count hrm
        rw [← h0]
        exact Nat.nth_monotone hinf hn1
      have hnth_pos : 0 < Nat.nth r (n - 1) := hpos _ (Nat.nth_mem_of_infinite hinf (n - 1))
      have hinv : (m : ℚ)⁻¹ ≤ ((Nat.nth r (n - 1) : ℕ) : ℚ)⁻¹ := by
        have h1 : ((Nat.nth r (n - 1) : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hnth_le
        have h2 : (0 : ℚ) < ((Nat.nth r (n - 1) : ℕ) : ℚ) := by exact_mod_cast hnth_pos
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le h2 h1
      have hsplit : (m : ℚ)⁻¹ + ∑ p ∈ T.erase m, (p : ℚ)⁻¹ = ∑ p ∈ T, (p : ℚ)⁻¹ :=
        Finset.add_sum_erase T (fun p : ℕ => (p : ℚ)⁻¹) hmT
      have hcarderase : (T.erase m).card = n - 1 := by
        rw [Finset.card_erase_of_mem hmT, hcard]
      have hT' : ∀ p ∈ T.erase m, r p := fun p hp => hT p (Finset.mem_of_mem_erase hp)
      have ih' := ih (n - 1) (by omega) (T.erase m) hcarderase hT'
      have hrange : ∑ i ∈ Finset.range n, ((Nat.nth r i : ℕ) : ℚ)⁻¹
          = ∑ i ∈ Finset.range (n - 1), ((Nat.nth r i : ℕ) : ℚ)⁻¹
            + ((Nat.nth r (n - 1) : ℕ) : ℚ)⁻¹ := by
        have hn : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn]
        rw [Finset.sum_range_succ]
      rw [hrange, ← hsplit]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      rw [hTne]
      simp only [Finset.sum_empty]
      exact Finset.sum_nonneg (fun i _ => by positivity)
-- simp.AI include end: sum_inv_le_nth

-- simp.AI include begin: nth_values sha256=95c9d37b42be5c3ac34b418dba01950bd9d24d2281e0cd2b95daab119a1380d7
theorem nth_of_count (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

theorem nth_values :
    (Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧ Nat.nth Nat.Prime 2 = 5 ∧
      Nat.nth Nat.Prime 3 = 7 ∧ Nat.nth Nat.Prime 4 = 11 ∧ Nat.nth Nat.Prime 5 = 13 ∧
      Nat.nth Nat.Prime 6 = 17 ∧ Nat.nth Nat.Prime 7 = 19 ∧ Nat.nth Nat.Prime 8 = 23) ∧
    (Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 0 = 3 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 1 = 5 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 2 = 7 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 3 = 11 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 4 = 13 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 5 = 17 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 6 = 19 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 7 = 23 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 8 = 29 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 9 = 31 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 10 = 37 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 11 = 41 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 12 = 43 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 13 = 47 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 14 = 53) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    exact nth_of_count _ _ _ (by norm_num) (by decide)
-- simp.AI include end: nth_values

theorem sum_inv_odd_prime_card_le_fifteen (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card ≤ 15) :
    ∑ p ∈ T, (p : ℚ)⁻¹ < 6 / 5 := by
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hT' : ∀ p ∈ T, (Nat.Prime p ∧ p ≠ 2) := fun p hp => ⟨hT p hp, h2 p hp⟩
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos T.card T rfl hT'
  have h2le : ∑ i ∈ Finset.range T.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 15,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  have h3 : ∑ i ∈ Finset.range 15,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 6 / 5 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  linarith
-- simp.AI include end: sum_inv_odd_prime_card_le_fifteen

theorem no_two_element_side_card_le_fifteen (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) (hcardM : M.primeFactors.card ≤ 15) : False := by
  obtain ⟨q1, q2, hq1p, hq2p, hne, hNprod, hMsum⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcardN
  have hex : ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ 0 < r ∧ r < s ∧ M = r + s ∧ N = r * s := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨q1, q2, hq1p, hq2p, hq1p.pos, h, hMsum, hNprod⟩
    · exact ⟨q2, q1, hq2p, hq1p, hq2p.pos, h, by omega, by rw [hNprod, mul_comm]⟩
  obtain ⟨r, s, hrp, hsp, hr0, hrs, hMs, hNs⟩ := hex
  have hT : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hSeq : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = (N : ℚ) / (M : ℚ) := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have : (0 : ℕ) < M := by omega
    exact_mod_cast this
  by_cases h2M : (2 : ℕ) ∈ M.primeFactors
  · have h2dvdM : 2 ∣ M := (Nat.mem_primeFactors.mp h2M).2.1
    have hcop2N : Nat.Coprime 2 N := by
      have h1 : Nat.Coprime N 2 := hcop.symm.coprime_dvd_right h2dvdM
      exact h1.symm
    have hnot2N : ¬ (2 ∣ N) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2N
    have hr3 : 3 ≤ r := by
      rcases lt_or_ge r 3 with hlt | hge
      · have hrval : r = 2 := by
          have := hrp.two_le
          omega
        exact absurd (by rw [hNs, hrval]; exact dvd_mul_right 2 s) hnot2N
      · exact hge
    have hs5 : 5 ≤ s := by
      have hne2 : s ≠ 2 := by omega
      obtain ⟨k, hk⟩ := Nat.Prime.odd_of_ne_two hsp hne2
      omega
    have hge : (15 / 8 : ℚ) ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
      rw [hSeq, hMs, hNs]
      have hr3q : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr3
      have hs5q : (5 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs5
      push_cast
      have hden : (0 : ℚ) < (r : ℚ) + (s : ℚ) := by linarith
      rw [le_div_iff₀ hden]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr3q) (sub_nonneg.mpr hs5q)]
    have hupper : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 17 / 10 := by
      have hins : insert 2 (M.primeFactors.erase 2) = M.primeFactors :=
        Finset.insert_erase h2M
      have hnot : (2 : ℕ) ∉ M.primeFactors.erase 2 := by simp
      have hcard' : (M.primeFactors.erase 2).card ≤ 15 := by
        rw [Finset.card_erase_of_mem h2M]
        omega
      have hT' : ∀ p ∈ M.primeFactors.erase 2, Nat.Prime p :=
        fun p hp => hT p (Finset.mem_of_mem_erase hp)
      have h2' : ∀ p ∈ M.primeFactors.erase 2, p ≠ 2 := fun p hp => Finset.ne_of_mem_erase hp
      have hb := sum_inv_odd_prime_card_le_fifteen (M.primeFactors.erase 2) hT' h2' hcard'
      have hsum : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
          = 1 / 2 + ∑ p ∈ M.primeFactors.erase 2, (p : ℚ)⁻¹ := by
        conv_lhs => rw [← hins]
        rw [Finset.sum_insert hnot]
        norm_num
      rw [hsum]
      linarith
    linarith
  · have h2' : ∀ p ∈ M.primeFactors, p ≠ 2 := by
      intro p hp hp2
      exact h2M (hp2 ▸ hp)
    have hb := sum_inv_odd_prime_card_le_fifteen M.primeFactors hT h2' hcardM
    have hr2 : r = 2 := by
      by_contra hne2
      have hro : Odd r := Nat.Prime.odd_of_ne_two hrp hne2
      have hs2 : s ≠ 2 := by
        have h1 := hrs
        have h2 := hrp.two_le
        omega
      have hso : Odd s := Nat.Prime.odd_of_ne_two hsp hs2
      obtain ⟨a, ha⟩ := hro
      obtain ⟨b, hb2⟩ := hso
      have h2dvdM : 2 ∣ M := ⟨a + b + 1, by rw [hMs, ha, hb2]; ring⟩
      exact h2M (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvdM, by omega⟩)
    have hs3 : 3 ≤ s := by omega
    have hge : (6 / 5 : ℚ) ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
      rw [hSeq, hNs, hMs, hr2]
      have hs3q : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
      have hden : (0 : ℚ) < 2 + (s : ℚ) := by linarith
      push_cast
      rw [le_div_iff₀ hden]
      nlinarith
    linarith
-- simp.AI include end: no_two_element_side_card_le_fifteen

theorem card_ge_sixteen_of_two_element_side (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) :
    16 ≤ M.primeFactors.card := by
  by_contra hcon
  have hle : M.primeFactors.card ≤ 15 := by omega
  exact no_two_element_side_card_le_fifteen M N hM hN hcop hsqM hsqN hMN hNM hcardN hle
-- simp.AI include end: card_ge_sixteen_of_two_element_side

theorem two_element_side_q2_gt_fiftythree (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hcardN : N.primeFactors.card = 2) : ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 < q2 ∧ N = q1 * q2 ∧ M = q1 + q2 ∧ 53 < q2 := by
  obtain ⟨q1, q2, hq1, hq2, hlt, hNfac, hMfac, hdom⟩ :=
    two_element_side_max_is_larger_prime M N hM hN hcop hsqM hsqN hMN hNM hcardN
  refine ⟨q1, q2, hq1, hq2, hlt, hNfac, hMfac, ?_⟩
  by_contra hcon
  have hq2le : q2 ≤ 53 := by omega
  have hcardM := card_ge_sixteen_of_two_element_side M N hM hN hcop hsqM hsqN hMN hNM hcardN
  set T : Finset ℕ := (Finset.range 53).filter Nat.Prime with hT
  have hTcard : T.card = 15 := by decide
  have hsub : M.primeFactors ⊆ T := by
    intro p hp
    have hpM := hdom p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    rw [hT]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpprime⟩
  have hcle := Finset.card_le_card hsub
  omega
