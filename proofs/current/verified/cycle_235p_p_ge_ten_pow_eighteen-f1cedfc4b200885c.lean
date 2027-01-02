import Mathlib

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

-- simp.AI include begin: cycle_235p_amgm_power_lt sha256=109ac2a1b808a7fa5d8998bffe8751cccabe0bea4a2c49d67e8f61ae85f450d8
-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree

-- simp.AI include begin: cycle_235p_recip_sum_lt_30_31 sha256=851fcfe5ca9012f3e14417e5e6bbed0c901fc43625e4c2db811a7599c2b61905
-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem cycle_235p_recip_sum_lt_30_31 (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ < 30 / 31 := by
  have hN2 : 2 ≤ N := by omega
  rw [inv_sum_eq_div N hN2 hsq, hderiv]
  have hcast : ((30 * p : ℕ) : ℚ) = 30 * (p : ℚ) := by push_cast; ring
  rw [hcast]
  have hNq : (N : ℚ) = 31 * (p : ℚ) + 30 := by rw [hN]; push_cast; ring
  rw [hNq]
  have hdiff : (30 : ℚ) / 31 - (30 * (p : ℚ)) / (31 * (p : ℚ) + 30)
      = 900 / (31 * (31 * (p : ℚ) + 30)) := by
    have h1 : (31 : ℚ) * (p : ℚ) + 30 ≠ 0 := by positivity
    have h2 : (31 : ℚ) ≠ 0 := by norm_num
    field_simp
    ring
  have hX : (30 * (p : ℚ)) / (31 * (p : ℚ) + 30)
      = 30 / 31 - 900 / (31 * (31 * (p : ℚ) + 30)) := by linarith [hdiff]
  rw [hX]
  have hpos : (0 : ℚ) < 900 / (31 * (31 * (p : ℚ) + 30)) := by positivity
  linarith
-- simp.AI include end: cycle_235p_recip_sum_lt_30_31

theorem cycle_235p_amgm_power_lt (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    (31 / 30 : ℝ) ^ N.primeFactors.card * (N.primeFactors.card : ℝ) ^ N.primeFactors.card < (N : ℝ) := by
  set S := N.primeFactors with hS
  have hN2 : 2 ≤ N := by omega
  have hkpos : 0 < S.card := by
    by_contra hcon
    have hzero : S.card = 0 := by omega
    have hempty : S = ∅ := Finset.card_eq_zero.mp hzero
    have hprod := prod_primeFactors_squarefree N hsq
    rw [← hS, hempty] at hprod
    simp at hprod
    omega
  have hprodR : (∏ q ∈ S, (q : ℝ)) = (N : ℝ) := by
    have h := (prod_primeFactors_squarefree N hsq).symm
    rw [← hS] at h
    have h2 : ((∏ q ∈ S, q : ℕ) : ℝ) = ((N : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    exact h2
  have hz : ∀ q ∈ S, (0 : ℝ) ≤ ((q : ℝ))⁻¹ := by
    intro q hq
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors (hS ▸ hq)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP.pos
    positivity
  have hw : ∀ q ∈ S, (0 : ℝ) ≤ (1 : ℝ) := fun _ _ => zero_le_one
  have hsum1 : (∑ q ∈ S, (1 : ℝ)) = (S.card : ℝ) := by simp
  have hwsum : (0 : ℝ) < ∑ q ∈ S, (1 : ℝ) := by
    rw [hsum1]
    exact_mod_cast hkpos
  have hamgm := Real.geom_mean_le_arith_mean S (fun _ => (1 : ℝ)) (fun q => ((q : ℝ))⁻¹) hw hwsum hz
  have hprod1 : (∏ q ∈ S, ((q : ℝ))⁻¹ ^ (1 : ℝ)) = ((N : ℝ))⁻¹ := by
    have h1 : ∀ q ∈ S, ((q : ℝ))⁻¹ ^ (1 : ℝ) = ((q : ℝ))⁻¹ := fun q _ => Real.rpow_one _
    rw [Finset.prod_congr rfl h1, Finset.prod_inv_distrib, hprodR]
  have hnum : (∑ q ∈ S, (1 : ℝ) * ((q : ℝ))⁻¹) = ∑ q ∈ S, ((q : ℝ))⁻¹ := by
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hprod1, hsum1, hnum] at hamgm
  set sR := ∑ q ∈ S, ((q : ℝ))⁻¹ with hsR
  have hkne : S.card ≠ 0 := by omega
  have hpow : (((N : ℝ))⁻¹ ^ ((S.card : ℝ))⁻¹) ^ S.card
      ≤ ((∑ q ∈ S, ((q : ℝ))⁻¹) / (S.card : ℝ)) ^ S.card :=
    pow_le_pow_left₀ (by positivity) hamgm S.card
  have hLHS : (((N : ℝ))⁻¹ ^ ((S.card : ℝ))⁻¹) ^ S.card = ((N : ℝ))⁻¹ :=
    Real.rpow_inv_natCast_pow (by positivity) hkne
  rw [hLHS, div_pow, ← hsR] at hpow
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hppos : (0 : ℝ) < (S.card : ℝ) ^ S.card := pow_pos (by exact_mod_cast hkpos) _
  have hone : (1 : ℝ) ≤ (N : ℝ) * (sR ^ S.card / (S.card : ℝ) ^ S.card) := by
    have hm := mul_le_mul_of_nonneg_left hpow (le_of_lt hNpos)
    rwa [mul_inv_cancel₀ (ne_of_gt hNpos)] at hm
  have hmult : (S.card : ℝ) ^ S.card ≤ (N : ℝ) * sR ^ S.card := by
    have hm := mul_le_mul_of_nonneg_right hone (le_of_lt hppos)
    have h2 : (N : ℝ) * (sR ^ S.card / (S.card : ℝ) ^ S.card) * (S.card : ℝ) ^ S.card
        = (N : ℝ) * sR ^ S.card := by
      field_simp
    have h3 : (1 : ℝ) * (S.card : ℝ) ^ S.card
        ≤ (N : ℝ) * (sR ^ S.card / (S.card : ℝ) ^ S.card) * (S.card : ℝ) ^ S.card := hm
    rw [h2, one_mul] at h3
    exact h3
  have hsRlt : sR < (30 : ℝ) / 31 := by
    have h := cycle_235p_recip_sum_lt_30_31 p N hp hp7 hsq hN hderiv
    have hcast : ((∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ : ℚ) : ℝ) = sR := by
      rw [← hS]
      push_cast
      exact hsR.symm
    have h30R : (((30 : ℚ) / 31 : ℚ) : ℝ) = (30 : ℝ) / 31 := by push_cast; norm_num
    rw [← hcast, ← h30R]
    exact_mod_cast h
  have hsRnn : 0 ≤ sR := Finset.sum_nonneg (fun q hq => hz q hq)
  have hpowlt : sR ^ S.card < ((30 : ℝ) / 31) ^ S.card :=
    pow_lt_pow_left₀ hsRlt hsRnn hkne
  have hklt : (S.card : ℝ) ^ S.card < (N : ℝ) * ((30 : ℝ) / 31) ^ S.card := by
    have hm := mul_lt_mul_of_pos_left hpowlt hNpos
    linarith [hmult, hm]
  have hposb : (0 : ℝ) < ((31 : ℝ) / 30) ^ S.card := by positivity
  have hmul2 := mul_lt_mul_of_pos_left hklt hposb
  have hone2 : ((31 : ℝ) / 30) ^ S.card * ((30 : ℝ) / 31) ^ S.card = 1 := by
    rw [← mul_pow]
    norm_num
  have hfinal : ((31 : ℝ) / 30) ^ S.card * (S.card : ℝ) ^ S.card < (N : ℝ) := by
    calc ((31 : ℝ) / 30) ^ S.card * (S.card : ℝ) ^ S.card
        < ((31 : ℝ) / 30) ^ S.card * ((N : ℝ) * ((30 : ℝ) / 31) ^ S.card) := hmul2
      _ = (N : ℝ) * (((31 : ℝ) / 30) ^ S.card * ((30 : ℝ) / 31) ^ S.card) := by ring
      _ = (N : ℝ) := by rw [hone2, mul_one]
  exact hfinal
-- simp.AI include end: cycle_235p_amgm_power_lt

theorem cycle_235p_p_ge_ten_pow_eighteen (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hcop : Nat.Coprime (30 * p) N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    10 ^ 18 ≤ p := by
  have hcard0 : 16 ≤ N.primeFactors.card :=
    cycle_235p_card_ge_sixteen p N hp hp7 hsq hcop hN hderiv
  have hlt0 := cycle_235p_amgm_power_lt p N hp hp7 hsq hN hderiv
  set k := N.primeFactors.card with hk
  have hcard : 16 ≤ k := by rw [hk]; exact hcard0
  have hlt : (31 / 30 : ℝ) ^ k * (k : ℝ) ^ k < (N : ℝ) := hlt0
  have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
  have h16k : (16 : ℝ) ^ 16 ≤ (k : ℝ) ^ k := by
    have a : (16 : ℝ) ^ 16 ≤ (16 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hcard
    have b : (16 : ℝ) ^ k ≤ (k : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hk16 k
    linarith
  have hbase : ((31 : ℝ) / 30) ^ 16 ≤ ((31 : ℝ) / 30) ^ k :=
    pow_le_pow_right₀ (by norm_num) hcard
  have hbig : ((248 : ℝ) / 15) ^ 16 ≤ (N : ℝ) := by
    have hmul : ((31 : ℝ) / 30) ^ 16 * (16 : ℝ) ^ 16
        ≤ ((31 : ℝ) / 30) ^ k * (k : ℝ) ^ k :=
      mul_le_mul hbase h16k (by positivity) (by positivity)
    have heq : ((31 : ℝ) / 30) ^ 16 * (16 : ℝ) ^ 16 = ((248 : ℝ) / 15) ^ 16 := by
      rw [← mul_pow]
      norm_num
    rw [heq] at hmul
    linarith [hmul, hlt]
  have hNcast : (N : ℝ) = 31 * (p : ℝ) + 30 := by
    rw [hN]
    push_cast
    ring
  have hnum : (31 : ℝ) * (10 : ℝ) ^ 18 + 30 < ((248 : ℝ) / 15) ^ 16 := by norm_num
  have hp10 : (10 : ℝ) ^ 18 ≤ (p : ℝ) := by nlinarith [hbig, hnum, hNcast]
  have hcast10 : ((10 ^ 18 : ℕ) : ℝ) = (10 : ℝ) ^ 18 := by push_cast; norm_num
  have hfinal : ((10 ^ 18 : ℕ) : ℝ) ≤ (p : ℝ) := by rw [hcast10]; exact hp10
  exact_mod_cast hfinal
