import Mathlib


-- simp.AI include begin: cycle_235p_pow15_bound sha256=08bdfb2589637720ed24b0bcea2654739b6dcbe343f2e1bb63615f924aeee2c8
-- simp.AI include begin: cycle_30p_N_factor_structure sha256=ee3904871eb0aceff8c4ecf0e16d3106ae9cba5231092aa08bfab0d3770299f3
private lemma pow_le_prod_of_le (s : Finset ℕ) (a : ℕ) (h : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ ∏ x ∈ s, x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s' hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, pow_succ,
        Nat.mul_comm (a ^ s'.card) a]
      have hx' : a ≤ x := h x (Finset.mem_insert_self x s')
      have ih' : a ^ s'.card ≤ ∏ y ∈ s', y := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      exact Nat.mul_le_mul hx' ih'

theorem cycle_30p_N_factor_structure (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    r ^ (N.primeFactors.card - 1) ≤ N / r := by
  classical
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrpos : 0 < r := hpr.pos
  have hprod : ∏ q ∈ N.primeFactors, q = N := Nat.prod_primeFactors_of_squarefree hsq
  have hsplit : N = r * ∏ q ∈ N.primeFactors.erase r, q := by
    conv_lhs => rw [← hprod]
    rw [Finset.mul_prod_erase N.primeFactors (fun x => x) hr]
  have hdiv : N / r = ∏ q ∈ N.primeFactors.erase r, q := by
    conv_lhs => rw [hsplit]
    exact Nat.mul_div_cancel_left _ hrpos
  have hcard : (N.primeFactors.erase r).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hr
  rw [← hcard, hdiv]
  exact pow_le_prod_of_le _ r (fun q hq => hrmin q (Finset.mem_of_mem_erase hq))
-- simp.AI include end: cycle_30p_N_factor_structure

theorem cycle_235p_pow15_bound (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hcard : 16 ≤ N.primeFactors.card) : r ^ 15 ≤ 31 * p + 30 := by
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have h1 : r ^ (N.primeFactors.card - 1) ≤ N / r :=
    cycle_30p_N_factor_structure p N r hp hp7 hsq hN hderiv hr hrmin
  have h2 : 15 ≤ N.primeFactors.card - 1 := by omega
  have h3 : r ^ 15 ≤ r ^ (N.primeFactors.card - 1) :=
    Nat.pow_le_pow_right hpr.pos h2
  have h4 : N / r ≤ N := Nat.div_le_self N r
  calc r ^ 15 ≤ r ^ (N.primeFactors.card - 1) := h3
    _ ≤ N / r := h1
    _ ≤ N := h4
    _ = 31 * p + 30 := hN
-- simp.AI include end: cycle_235p_pow15_bound

-- simp.AI include begin: cycle_235p_card_ge_sixteen sha256=bcf24d34f9f430f22504ad55425143e1fbebb317dd10498e794f28837a9f0ac9
-- simp.AI include begin: cycle_235p_sum_ge sha256=07efe305aa6ab67ab4a28e6ad59ba862416b3de0f4336904e14c8a000e7329c6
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

theorem cycle_235p_sum_ge (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30)
    (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) :
    (210 : ℚ) / 247 ≤ ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
  have hN2 : 2 ≤ N := by omega
  have hS : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (30 * (p : ℚ)) / (N : ℚ) := by
    rw [inv_sum_eq_div N hN2 hsq, hderiv]
    push_cast
    ring
  rw [hS]
  have hNQ : (N : ℚ) = 31 * (p : ℚ) + 30 := by
    rw [hN]
    push_cast
    ring
  rw [hNQ]
  have hp7q : (7 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp7
  have hpos : (0 : ℚ) < 31 * (p : ℚ) + 30 := by linarith
  have hdiff : (30 * (p : ℚ)) / (31 * (p : ℚ) + 30) - (210 : ℚ) / 247
      = (900 * (p : ℚ) - 6300) / (247 * (31 * (p : ℚ) + 30)) := by
    field_simp
    ring
  have hnn : (0 : ℚ) ≤ (900 * (p : ℚ) - 6300) / (247 * (31 * (p : ℚ) + 30)) := by
    apply div_nonneg
    · nlinarith
    · nlinarith
  linarith
-- simp.AI include end: cycle_235p_sum_ge

-- simp.AI include begin: sum_inv_le_of_card_le_fifteen_seven sha256=a2c60df572b629699c89f47e8ba8402a6f66cb7e8fc306279ccfc4585337f6c7
-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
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

theorem sum_inv_le_of_card_le_fifteen_seven (T : Finset ℕ) (hT : ∀ q ∈ T, Nat.Prime q ∧ 7 ≤ q)
    (hcard : T.card ≤ 15) : ∑ q ∈ T, (q : ℚ)⁻¹ < 210 / 247 := by
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max a 7 + 1)
    refine ⟨p, ⟨hpp, by omega⟩, by omega⟩
  have hpos : ∀ x, (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) x → 0 < x := by
    intro x hx
    exact hx.1.pos
  have key := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) hinf hpos T.card T rfl hT
  have hv : (Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 0 = 7 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 1 = 11 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 2 = 13 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 3 = 17 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 4 = 19 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 5 = 23 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 6 = 29 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 7 = 31 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 8 = 37 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 9 = 41 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 10 = 43 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 11 = 47 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 12 = 53 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 13 = 59 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 14 = 61) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact nth_of_count _ _ _ (by norm_num) (by decide)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hv
  have hle15 : ∑ i ∈ Finset.range T.card, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 15, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hcard)
      (fun i _ _ => by positivity)
  have hsum : ∑ i ∈ Finset.range 15,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹ < 210 / 247 := by
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
    norm_num
  linarith
-- simp.AI include end: sum_inv_le_of_card_le_fifteen_seven

theorem cycle_235p_card_ge_sixteen (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hcop : Nat.Coprime (30 * p) N) (hN : N = 31 * p + 30)
    (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) :
    16 ≤ N.primeFactors.card := by
  by_contra hcon
  have hcard : N.primeFactors.card ≤ 15 := by omega
  have hge7 : ∀ q ∈ N.primeFactors, Nat.Prime q ∧ 7 ≤ q := by
    intro q hq
    have hpr := Nat.prime_of_mem_primeFactors hq
    have hNq : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hnot : ¬ q ∣ 30 * p := by
      intro h30
      have hg : q ∣ Nat.gcd (30 * p) N := Nat.dvd_gcd h30 hNq
      rw [hcop.gcd_eq_one] at hg
      have hle1 : q ≤ 1 := Nat.le_of_dvd (by norm_num) hg
      have h2le := hpr.two_le
      omega
    refine ⟨hpr, ?_⟩
    by_contra hlt7
    have hlt : q < 7 := by omega
    have hq2 := hpr.two_le
    interval_cases q
    · exact hnot (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 30) p)
    · exact hnot (dvd_mul_of_dvd_left (by norm_num : (3 : ℕ) ∣ 30) p)
    · norm_num at hpr
    · exact hnot (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 30) p)
    · norm_num at hpr
  have hle := sum_inv_le_of_card_le_fifteen_seven N.primeFactors hge7 hcard
  have hge := cycle_235p_sum_ge p N hp hp7 hsq hN hderiv
  linarith
-- simp.AI include end: cycle_235p_card_ge_sixteen

private lemma coprime_30p_31p30 (p : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) :
    Nat.Coprime (30 * p) (31 * p + 30) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨q, hqP, hqg⟩ := Nat.exists_prime_and_dvd hg
  have hq1 : q ∣ 30 * p := dvd_trans hqg (Nat.gcd_dvd_left _ _)
  have hq2 : q ∣ 31 * p + 30 := dvd_trans hqg (Nat.gcd_dvd_right _ _)
  have h900 : q ∣ 900 := by
    have ha : q ∣ 31 * (30 * p) := dvd_mul_of_dvd_right hq1 31
    have hb : q ∣ 30 * (31 * p + 30) := dvd_mul_of_dvd_right hq2 30
    have e1 : 31 * (30 * p) = 930 * p := by ring
    have e2 : 30 * (31 * p + 30) = 930 * p + 900 := by ring
    have hle : 31 * (30 * p) ≤ 30 * (31 * p + 30) := by rw [e1, e2]; omega
    have hsub : q ∣ 30 * (31 * p + 30) - 31 * (30 * p) := Nat.dvd_sub hb ha
    have heq : 30 * (31 * p + 30) - 31 * (30 * p) = 900 := by rw [e2, e1]; omega
    rwa [heq] at hsub
  have hq30 : q ∣ 30 := by
    have h2 : q ∣ 2 ^ 2 * 3 ^ 2 * 5 ^ 2 := by
      have : (2 : ℕ) ^ 2 * 3 ^ 2 * 5 ^ 2 = 900 := by norm_num
      rw [this]; exact h900
    rcases hqP.dvd_mul.mp h2 with hA | hB
    · rcases hqP.dvd_mul.mp hA with h2' | h3'
      · have hq2' : q ∣ 2 := hqP.dvd_of_dvd_pow h2'
        have hqe : q = 2 := (Nat.prime_dvd_prime_iff_eq hqP Nat.prime_two).mp hq2'
        rw [hqe]; norm_num
      · have hq3' : q ∣ 3 := hqP.dvd_of_dvd_pow h3'
        have hqe : q = 3 := (Nat.prime_dvd_prime_iff_eq hqP Nat.prime_three).mp hq3'
        rw [hqe]; norm_num
    · have hq5' : q ∣ 5 := hqP.dvd_of_dvd_pow hB
      have hqe : q = 5 := (Nat.prime_dvd_prime_iff_eq hqP (by norm_num : Nat.Prime 5)).mp hq5'
      rw [hqe]; norm_num
  have hq31p : q ∣ 31 * p := by
    have hle : 30 ≤ 31 * p + 30 := by omega
    have hsub : q ∣ 31 * p + 30 - 30 := Nat.dvd_sub hq2 hq30
    have heq : 31 * p + 30 - 30 = 31 * p := by omega
    rwa [heq] at hsub
  rcases hqP.dvd_mul.mp hq31p with h31 | hpdiv
  · have hqe : q = 31 := (Nat.prime_dvd_prime_iff_eq hqP (by norm_num : Nat.Prime 31)).mp h31
    rw [hqe] at hq30
    norm_num at hq30
  · have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hqP hp).mp hpdiv
    have hp30 : p ∣ 30 := by rw [← hqe]; exact hq30
    have hp30' : p ∣ 2 * (3 * 5) := by simpa using hp30
    rcases hp.dvd_mul.mp hp30' with h | h
    · have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      omega
    · rcases hp.dvd_mul.mp h with h' | h'
      · have h3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h'
        omega
      · have h5 : p = 5 :=
          (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h'
        omega

private lemma pow_le_prod_aux2 (s : Finset ℕ) (a : ℕ) (h : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ ∏ x ∈ s, x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s' hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, pow_succ,
        Nat.mul_comm (a ^ s'.card) a]
      exact Nat.mul_le_mul (h x (Finset.mem_insert_self x s'))
        (ih (fun y hy => h y (Finset.mem_insert_of_mem hy)))

private lemma two_prime_floor (N r s : ℕ) (hsq : Squarefree N) (hr : r ∈ N.primeFactors)
    (hs : s ∈ N.primeFactors) (hne : r ≠ s)
    (hsmin : ∀ q ∈ N.primeFactors, q = r ∨ s ≤ q)
    (hcard : 2 ≤ N.primeFactors.card) :
    s ^ (N.primeFactors.card - 2) ≤ N / (r * s) := by
  classical
  set T := (N.primeFactors.erase r).erase s with hT
  have hme : s ∈ N.primeFactors.erase r := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hs⟩
  have hprod : ∏ q ∈ N.primeFactors, q = N := Nat.prod_primeFactors_of_squarefree hsq
  have e1 : ∏ q ∈ N.primeFactors, q = r * ∏ q ∈ N.primeFactors.erase r, q :=
    (Finset.mul_prod_erase N.primeFactors (fun x => x) hr).symm
  have e2 : ∏ q ∈ N.primeFactors.erase r, q = s * ∏ q ∈ T, q :=
    (Finset.mul_prod_erase (N.primeFactors.erase r) (fun x => x) hme).symm
  have hsplit : N = (r * s) * ∏ q ∈ T, q := by
    rw [← hprod, e1, e2]
    ring
  have hcardT : T.card = N.primeFactors.card - 2 := by
    have h1 : (N.primeFactors.erase r).card = N.primeFactors.card - 1 :=
      Finset.card_erase_of_mem hr
    have h2 : T.card = (N.primeFactors.erase r).card - 1 := Finset.card_erase_of_mem hme
    rw [hT, h2, h1]
    omega
  have hTle : ∀ q ∈ T, s ≤ q := by
    intro q hq
    have hq' : q ∈ N.primeFactors.erase r := Finset.mem_of_mem_erase hq
    have hqN : q ∈ N.primeFactors := Finset.mem_of_mem_erase hq'
    have hqne : q ≠ r := (Finset.mem_erase.mp hq').1
    rcases hsmin q hqN with h | h
    · exact absurd h hqne
    · exact h
  have hfloor : s ^ T.card ≤ ∏ q ∈ T, q := pow_le_prod_aux2 T s hTle
  have hdiv : N / (r * s) = ∏ q ∈ T, q := by
    rw [hsplit, Nat.mul_div_cancel_left _ (Nat.mul_pos
      (Nat.prime_of_mem_primeFactors hr).pos (Nat.prime_of_mem_primeFactors hs).pos)]
  rw [← hcardT, hdiv]
  exact hfloor

theorem no_cycle_235p_of_prime_power_pair (p N r s : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hs : s ∈ N.primeFactors) (hsmin : ∀ q ∈ N.primeFactors, q = r ∨ s ≤ q) :
    r ^ 15 ≤ 31 * p + 30 ∧ s ^ 14 ≤ 31 * p + 30 := by
  have hcop : Nat.Coprime (30 * p) N := by
    rw [hN]
    exact coprime_30p_31p30 p hp hp7
  have hcard : 16 ≤ N.primeFactors.card :=
    cycle_235p_card_ge_sixteen p N hp hp7 hsq hcop hN hderiv
  have hr15 : r ^ 15 ≤ 31 * p + 30 :=
    cycle_235p_pow15_bound p N r hp hp7 hsq hN hderiv hr hrmin hcard
  refine ⟨hr15, ?_⟩
  by_cases hre : r = s
  · have h1 : s ^ 14 ≤ s ^ 15 :=
      Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hs).pos (by norm_num)
    have h2 : s ^ 15 ≤ 31 * p + 30 := by
      rw [← hre]
      exact hr15
    linarith [h1, h2]
  · have hfloor := two_prime_floor N r s hsq hr hs hre hsmin (by omega)
    have : s ^ 14 ≤ s ^ (N.primeFactors.card - 2) :=
      Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hs).pos (by omega)
    have hdiv : N / (r * s) ≤ N := Nat.div_le_self N (r * s)
    calc s ^ 14 ≤ s ^ (N.primeFactors.card - 2) := this
      _ ≤ N / (r * s) := hfloor
      _ ≤ N := hdiv
      _ = 31 * p + 30 := hN
