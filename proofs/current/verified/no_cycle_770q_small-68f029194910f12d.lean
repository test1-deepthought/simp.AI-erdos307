import Mathlib

-- simp.AI include begin: card_770q_at_q13 sha256=a973420bdf60d773dd0673e0ab6d6e250b49a41b55eaa9d8d86c82b6b6785d37
-- 719 * 13 + 770 = 10117 = 67 * 151, so its prime factor set is {67, 151} and card = 2 < 17.
theorem card_770q_at_q13 : (719 * 13 + 770).primeFactors.card < 17 := by
  have e : (719 * 13 + 770 : ℕ) = 67 * 151 := by norm_num
  have h67 : Nat.Prime 67 := by norm_num
  have h151 : Nat.Prime 151 := by norm_num
  rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num), h67.primeFactors, h151.primeFactors]
  simp
-- simp.AI include end: card_770q_at_q13

-- simp.AI include begin: card_770q_at_q17 sha256=5d5d45d1d392c92692972a70fbf326f82ee9acb130237f8f9d96575a098ecaab
-- 719 * 17 + 770 = 12993 = 3 * 61 * 71, so its prime factor set is {3, 61, 71} and card = 3 < 17.
theorem card_770q_at_q17 : (719 * 17 + 770).primeFactors.card < 17 := by
  have e : (719 * 17 + 770 : ℕ) = 3 * 61 * 71 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h61 : Nat.Prime 61 := by norm_num
  have h71 : Nat.Prime 71 := by norm_num
  rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    h3.primeFactors, h61.primeFactors, h71.primeFactors]
  simp
-- simp.AI include end: card_770q_at_q17

-- simp.AI include begin: cycle_770q_card_ge_seventeen sha256=b3d5bfa45d912d0c61076147f1287f462291956422a11afacc967ed66368c9da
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

theorem nth_of_count (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

lemma nth_values_770 :
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 0 = 3 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 1 = 13 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 2 = 17 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 3 = 19 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 4 = 23 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 5 = 29 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 6 = 31 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 7 = 37 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 8 = 41 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 9 = 43 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 10 = 47 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 11 = 53 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 12 = 59 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 13 = 61 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 14 = 67 ∧
    Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) 15 = 71 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact nth_of_count _ _ _ (by norm_num) (by decide)

lemma sum_inv_770q_le (T : Finset ℕ)
    (hT : ∀ p ∈ T, p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) (hcard : T.card ≤ 16) :
    ∑ p ∈ T, (p : ℚ)⁻¹ < 10010 / 10117 := by
  have hinf : (Set.ofPred (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p))).Infinite := by
    have hfin : ({p : ℕ | p < 13} : Set ℕ).Finite := Set.finite_lt_nat 13
    have hA : ({p : ℕ | Nat.Prime p} \ {p : ℕ | Nat.Prime p ∧ p < 13}).Infinite :=
      Nat.infinite_setOf_prime.diff (hfin.subset (fun x hx => hx.2))
    refine hA.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq] at hx
    simp only [Set.mem_setOf_eq]
    by_cases h13 : 13 ≤ x
    · exact Or.inr ⟨hx.1, h13⟩
    · exact absurd ⟨hx.1, by omega⟩ hx.2
  have hpos : ∀ x : ℕ, (x = 3 ∨ (Nat.Prime x ∧ 13 ≤ x)) → 0 < x := by
    intro x hx
    rcases hx with h | ⟨h, _⟩
    · omega
    · exact h.pos
  have h1 := sum_inv_le_nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) hinf hpos
    T.card T rfl hT
  have h2 : ∑ i ∈ Finset.range T.card,
        ((Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 16,
        ((Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  have h3 : ∑ i ∈ Finset.range 16,
        ((Nat.nth (fun p : ℕ => p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p)) i : ℕ) : ℚ)⁻¹
      < 10010 / 10117 := by
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ :=
      nth_values_770
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0]
    norm_num
  linarith

theorem primeFactors_770q_shape (q N : ℕ) (hq : Nat.Prime q) (hq13 : 13 ≤ q)
    (hN : N = 719 * q + 770) :
    ∀ p ∈ N.primeFactors, p = 3 ∨ (Nat.Prime p ∧ 13 ≤ p) := by
  intro p hp
  have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hpd : p ∣ N := (Nat.mem_primeFactors.mp hp).2.1
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hne3, hp13⟩ := hcon
  have hlt : p < 13 := by
    have h1 : ¬ (13 ≤ p) := fun h => hp13 ⟨hpp, h⟩
    omega
  have h2p : 2 ≤ p := hpp.two_le
  have hmem : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
    interval_cases p
    · norm_num
    · norm_num
    · norm_num at hpp
    · norm_num
    · norm_num at hpp
    · norm_num
    · norm_num at hpp
    · norm_num at hpp
    · norm_num at hpp
    · norm_num
    · norm_num at hpp
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · have h3 : (2 : ℕ) ∣ 719 * q + 770 := by rw [← hN]; exact hpd
    have h4 : (2 : ℕ) ∣ 719 * q := by
      have hh := Nat.dvd_sub h3 (by norm_num : (2 : ℕ) ∣ 770)
      have heq : 719 * q + 770 - 770 = 719 * q := by omega
      rwa [heq] at hh
    rcases hpp.dvd_mul.mp h4 with h | h
    · norm_num at h
    · have := (Nat.prime_dvd_prime_iff_eq hpp hq).mp h
      omega
  · exact absurd rfl hne3
  · have h3 : (5 : ℕ) ∣ 719 * q + 770 := by rw [← hN]; exact hpd
    have h4 : (5 : ℕ) ∣ 719 * q := by
      have hh := Nat.dvd_sub h3 (by norm_num : (5 : ℕ) ∣ 770)
      have heq : 719 * q + 770 - 770 = 719 * q := by omega
      rwa [heq] at hh
    rcases hpp.dvd_mul.mp h4 with h | h
    · norm_num at h
    · have := (Nat.prime_dvd_prime_iff_eq hpp hq).mp h
      omega
  · have h3 : (7 : ℕ) ∣ 719 * q + 770 := by rw [← hN]; exact hpd
    have h4 : (7 : ℕ) ∣ 719 * q := by
      have hh := Nat.dvd_sub h3 (by norm_num : (7 : ℕ) ∣ 770)
      have heq : 719 * q + 770 - 770 = 719 * q := by omega
      rwa [heq] at hh
    rcases hpp.dvd_mul.mp h4 with h | h
    · norm_num at h
    · have := (Nat.prime_dvd_prime_iff_eq hpp hq).mp h
      omega
  · have h3 : (11 : ℕ) ∣ 719 * q + 770 := by rw [← hN]; exact hpd
    have h4 : (11 : ℕ) ∣ 719 * q := by
      have hh := Nat.dvd_sub h3 (by norm_num : (11 : ℕ) ∣ 770)
      have heq : 719 * q + 770 - 770 = 719 * q := by omega
      rwa [heq] at hh
    rcases hpp.dvd_mul.mp h4 with h | h
    · norm_num at h
    · have := (Nat.prime_dvd_prime_iff_eq hpp hq).mp h
      omega

theorem cycle_770q_card_ge_seventeen (q N : ℕ) (hq : Nat.Prime q) (hq13 : 13 ≤ q)
    (hN : N = 719 * q + 770)
    (hNM : (∑ s ∈ N.primeFactors, N / s) = 770 * q) :
    17 ≤ N.primeFactors.card := by
  by_contra hcon
  have hcard : N.primeFactors.card ≤ 16 := by omega
  have hshape := primeFactors_770q_shape q N hq hq13 hN
  have hbound := sum_inv_770q_le N.primeFactors hshape hcard
  have hNpos : 0 < N := by omega
  have key : ∀ p ∈ N.primeFactors, (p : ℚ)⁻¹ = ((N / p : ℕ) : ℚ) / N := by
    intro p hp
    have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hpd : p ∣ N := (Nat.mem_primeFactors.mp hp).2.1
    have h0 : p * (N / p) = N := Nat.mul_div_cancel' hpd
    have hmul : (N : ℚ) = (p : ℚ) * ((N / p : ℕ) : ℚ) := by
      calc (N : ℚ) = ((p * (N / p) : ℕ) : ℚ) := by rw [h0]
        _ = (p : ℚ) * ((N / p : ℕ) : ℚ) := by push_cast; ring
    have hp0 : (p : ℚ) ≠ 0 := by
      have h := hpp.pos
      exact_mod_cast h.ne'
    have hc0 : ((N / p : ℕ) : ℚ) ≠ 0 := by
      intro hz
      have h1 : (N : ℚ) = 0 := by rw [hmul, hz, mul_zero]
      have h2 : N = 0 := by exact_mod_cast h1
      omega
    rw [hmul]
    field_simp
  have hsum : (∑ p ∈ N.primeFactors, (p : ℚ)⁻¹) = (770 * q : ℚ) / N := by
    rw [Finset.sum_congr rfl key]
    rw [← Finset.sum_div]
    have hcast : ((∑ p ∈ N.primeFactors, (N / p : ℕ) : ℚ)) = ((770 * q : ℕ) : ℚ) := by
      have h := congrArg (fun x : ℕ => (x : ℚ)) hNM
      push_cast at h ⊢
      exact h
    rw [hcast]
    push_cast
    ring
  have hq13' : (13 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq13
  have hclear : (10010 : ℚ) * (719 * (q : ℚ) + 770) ≤ 10117 * (770 * (q : ℚ)) := by
    nlinarith [hq13']
  have hlow : (10010 : ℚ) / 10117 ≤ (770 * q : ℚ) / N := by
    rw [hN]
    push_cast
    rw [le_div_iff₀ (by positivity : (0 : ℚ) < 719 * (q : ℚ) + 770)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℚ) < 10117)]
    linarith [hclear]
  have hlow' : (10010 : ℚ) / 10117 ≤ ∑ p ∈ N.primeFactors, (p : ℚ)⁻¹ := by
    rw [hsum]
    exact hlow
  linarith
-- simp.AI include end: cycle_770q_card_ge_seventeen
theorem no_cycle_770q_small (q N : ℕ) (hq : Nat.Prime q) (hq13 : 13 ≤ q) (hq17 : q ≤ 17)
    (hN : N = 719 * q + 770)
    (hNM : (∑ s ∈ N.primeFactors, N / s) = 770 * q) : False := by
  have hcard := cycle_770q_card_ge_seventeen q N hq hq13 hN hNM
  interval_cases q <;> norm_num at hq
  · have hN' : N = 719 * 13 + 770 := hN
    rw [hN'] at hcard
    have hlt := card_770q_at_q13
    omega
  · have hN' : N = 719 * 17 + 770 := hN
    rw [hN'] at hcard
    have hlt := card_770q_at_q17
    omega
