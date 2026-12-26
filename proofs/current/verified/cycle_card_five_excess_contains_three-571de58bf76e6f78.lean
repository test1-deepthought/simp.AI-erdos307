import Mathlib

-- card-five excess side contains 2 and 3

-- simp.AI include begin: cycle_card_five_excess_contains_two sha256=c24f9b89e7795a1f1883a970844b8cf7234756a0d9a3626f1b25e1fbc9852521
-- card-five excess side forces 2

-- simp.AI include begin: five_prime_recip_excess_contains_two sha256=771a1339d7748df138fe90e130bd4b5586c2ed6173b15e282110184112788229
-- dependencies staged first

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

theorem five_prime_recip_excess_contains_two (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card = 5) (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) : (2 : ℕ) ∈ P := by
  by_contra h2
  have hinfOdd : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  have hposOdd : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hT : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 :=
    fun p hp => ⟨hP p hp, fun hpe => h2 (hpe ▸ hp)⟩
  have hb := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinfOdd hposOdd P.card P rfl hT
  have hsum5 : ∑ i ∈ Finset.range P.card,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
        = 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 := by
    rw [hcard]
    obtain ⟨w0, w1, w2, w3, w4, _⟩ := nth_values.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [w4, w3, w2, w1, w0]
    norm_num
  rw [hsum5] at hb
  norm_num at hb
  linarith
-- simp.AI include end: five_prime_recip_excess_contains_two
theorem cycle_card_five_excess_contains_two (M N : ℕ)
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardM : M.primeFactors.card = 5)
    (hexcess : 1 < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) :
    (2 : ℕ) ∈ M.primeFactors := by
  exact five_prime_recip_excess_contains_two M.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hcardM hexcess
-- simp.AI include end: cycle_card_five_excess_contains_two

-- simp.AI include begin: cycle_card_five_excess_dichotomy sha256=ac44de6abc3e2bb0d0c026591f0113d15e0dec5a41870334c0fbf4708f7c541a
-- card-five excess side forces 3 after the 3-free stratum is closed

-- simp.AI include begin: no_cycle_card_five_without_three sha256=957689d1f650fb261a83539a5d04c1e5e383a6a10b01bf7239ac6154452f7e9f
-- scratch for the 3-free card-5 cycle exclusion

-- simp.AI include begin: five_prime_770_q_eq_thirteen sha256=53573b3add1f9163265edce8725c1b15a6d1329694af8a76cfebd66e0e504915
-- scratch

-- simp.AI include begin: five_prime_770_family_structure sha256=d02bc1d05804f3de5ebca958a3542b3af987f11293c686d3eea64675e9cc4320
-- parametric form of the 3-free five-element excess stratum

-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
theorem excess_card_five_without_three_contains_five (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card = 5) (h3 : (3 : ℕ) ∉ P) (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) : (5 : ℕ) ∈ P := by
  have h2 : (2 : ℕ) ∈ P := five_prime_recip_excess_contains_two P hP hcard h
  by_contra h5
  have hcardE : (P.erase 2).card = 4 := by
    rw [Finset.card_erase_of_mem h2, hcard]
  have hsplit : (2 : ℚ)⁻¹ + ∑ p ∈ P.erase 2, (p : ℚ)⁻¹ = ∑ p ∈ P, (p : ℚ)⁻¹ :=
    Finset.add_sum_erase P (fun p : ℕ => (p : ℚ)⁻¹) h2
  have hsumT : (1 : ℚ) / 2 < ∑ p ∈ P.erase 2, (p : ℚ)⁻¹ := by
    rw [← hsplit] at h
    norm_num at h ⊢
    linarith
  have hinf7 : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ {p : ℕ | p < 7}).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_lt_nat 7)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq] at hx ⊢
    exact ⟨hx.1, by omega⟩
  have hpos7 : ∀ x : ℕ, (Nat.Prime x ∧ 7 ≤ x) → 0 < x := fun x hx => hx.1.pos
  have hT7 : ∀ p ∈ P.erase 2, Nat.Prime p ∧ 7 ≤ p := by
    intro p hp
    have hpP : p ∈ P := Finset.mem_of_mem_erase hp
    have hpne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    refine ⟨hP p hpP, ?_⟩
    have h2le : 2 ≤ p := (hP p hpP).two_le
    by_contra hlt
    push_neg at hlt
    interval_cases p
    · exact absurd rfl hpne
    · exact h3 hpP
    · exact absurd (hP _ hpP) (by norm_num)
    · exact h5 hpP
    · exact absurd (hP _ hpP) (by norm_num)
  have hb := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) hinf7 hpos7
    4 (P.erase 2) hcardE hT7
  have hnth : Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 0 = 7 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 1 = 11 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 2 = 13 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 3 = 17 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact nth_of_count _ _ _ (by norm_num) (by decide)
  have hsum4 : ∑ i ∈ Finset.range 4,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹
        = 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 := by
    obtain ⟨w0, w1, w2, w3⟩ := hnth
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [w3, w2, w1, w0]
    norm_num
  rw [hsum4] at hb
  norm_num at hb
  linarith
-- simp.AI include end: excess_card_five_without_three_contains_five

-- simp.AI include begin: excess_card_five_without_three_contains_seven sha256=c3c97fb727372cdd50d16d9dd730e985c048f4fbb2606af40a4a9738c16b8eed
-- completion of the 3-free five-element excess stratum: 7 is forced

-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
theorem excess_card_five_without_three_contains_seven (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card = 5) (h3 : (3 : ℕ) ∉ P) (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) : (7 : ℕ) ∈ P := by
  have h2 : (2 : ℕ) ∈ P := five_prime_recip_excess_contains_two P hP hcard h
  have h5 : (5 : ℕ) ∈ P := excess_card_five_without_three_contains_five P hP hcard h3 h
  by_contra h7
  have h5mem : (5 : ℕ) ∈ P.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h5⟩
  have hcardU : ((P.erase 2).erase 5).card = 3 := by
    rw [Finset.card_erase_of_mem h5mem, Finset.card_erase_of_mem h2, hcard]
  have hs1 : (2 : ℚ)⁻¹ + ∑ p ∈ P.erase 2, (p : ℚ)⁻¹ = ∑ p ∈ P, (p : ℚ)⁻¹ :=
    Finset.add_sum_erase P (fun p : ℕ => (p : ℚ)⁻¹) h2
  have hs2 : (5 : ℚ)⁻¹ + ∑ p ∈ (P.erase 2).erase 5, (p : ℚ)⁻¹
      = ∑ p ∈ P.erase 2, (p : ℚ)⁻¹ :=
    Finset.add_sum_erase (P.erase 2) (fun p : ℕ => (p : ℚ)⁻¹) h5mem
  have hsumU : (3 : ℚ) / 10 < ∑ p ∈ (P.erase 2).erase 5, (p : ℚ)⁻¹ := by
    rw [← hs1, ← hs2] at h
    norm_num at h ⊢
    linarith
  have hinf11 : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ 11 ≤ p)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ {p : ℕ | p < 11}).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_lt_nat 11)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq] at hx ⊢
    exact ⟨hx.1, by omega⟩
  have hpos11 : ∀ x : ℕ, (Nat.Prime x ∧ 11 ≤ x) → 0 < x := fun x hx => hx.1.pos
  have hU11 : ∀ p ∈ (P.erase 2).erase 5, Nat.Prime p ∧ 11 ≤ p := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have h2' := Finset.mem_erase.mp h1.2
    have hpP : p ∈ P := h2'.2
    refine ⟨hP p hpP, ?_⟩
    have h2le : 2 ≤ p := (hP p hpP).two_le
    by_contra hlt
    push_neg at hlt
    interval_cases p
    · exact absurd rfl h2'.1
    · exact h3 hpP
    · exact absurd (hP _ hpP) (by norm_num)
    · exact absurd rfl h1.1
    · exact absurd (hP _ hpP) (by norm_num)
    · exact h7 hpP
    · exact absurd (hP _ hpP) (by norm_num)
    · exact absurd (hP _ hpP) (by norm_num)
    · exact absurd (hP _ hpP) (by norm_num)
  have hb := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ 11 ≤ p) hinf11 hpos11
    3 ((P.erase 2).erase 5) hcardU hU11
  have hnth : Nat.nth (fun p : ℕ => Nat.Prime p ∧ 11 ≤ p) 0 = 11 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 11 ≤ p) 1 = 13 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 11 ≤ p) 2 = 17 := by
    refine ⟨?_, ?_, ?_⟩ <;> exact nth_of_count _ _ _ (by norm_num) (by decide)
  have hsum3 : ∑ i ∈ Finset.range 3,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 11 ≤ p) i : ℕ) : ℚ)⁻¹
        = 1 / 11 + 1 / 13 + 1 / 17 := by
    obtain ⟨w0, w1, w2⟩ := hnth
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [w2, w1, w0]
    norm_num
  rw [hsum3] at hb
  norm_num at hb
  linarith
-- simp.AI include end: excess_card_five_without_three_contains_seven
theorem five_prime_770_family_structure (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card = 5) (h3 : (3 : ℕ) ∉ P) (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) :
    ∃ q : ℕ, Nat.Prime q ∧ 13 ≤ q ∧ P = {2, 5, 7, 11, q} := by
  have h2 : (2 : ℕ) ∈ P := five_prime_recip_excess_contains_two P hP hcard h
  have h5 : (5 : ℕ) ∈ P := excess_card_five_without_three_contains_five P hP hcard h3 h
  have h7 : (7 : ℕ) ∈ P := excess_card_five_without_three_contains_seven P hP hcard h3 h
  have h11 : (11 : ℕ) ∈ P := by
    by_contra h11
    have h5m : (5 : ℕ) ∈ P.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h5⟩
    have h7a : (7 : ℕ) ∈ P.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h7⟩
    have h7m : (7 : ℕ) ∈ (P.erase 2).erase 5 := Finset.mem_erase.mpr ⟨by norm_num, h7a⟩
    set U := (((P.erase 2).erase 5).erase 7) with hUdef
    have hcardU : U.card = 2 := by
      rw [hUdef, Finset.card_erase_of_mem h7m, Finset.card_erase_of_mem h5m,
        Finset.card_erase_of_mem h2, hcard]
    have hs1 : (2 : ℚ)⁻¹ + ∑ p ∈ P.erase 2, (p : ℚ)⁻¹ = ∑ p ∈ P, (p : ℚ)⁻¹ :=
      Finset.add_sum_erase P (fun p : ℕ => (p : ℚ)⁻¹) h2
    have hs2 : (5 : ℚ)⁻¹ + ∑ p ∈ (P.erase 2).erase 5, (p : ℚ)⁻¹
        = ∑ p ∈ P.erase 2, (p : ℚ)⁻¹ :=
      Finset.add_sum_erase (P.erase 2) (fun p : ℕ => (p : ℚ)⁻¹) h5m
    have hs3 : (7 : ℚ)⁻¹ + ∑ p ∈ U, (p : ℚ)⁻¹
        = ∑ p ∈ (P.erase 2).erase 5, (p : ℚ)⁻¹ := by
      rw [hUdef]
      exact Finset.add_sum_erase _ (fun p : ℕ => (p : ℚ)⁻¹) h7m
    have hsumU : (11 : ℚ) / 70 < ∑ p ∈ U, (p : ℚ)⁻¹ := by
      rw [← hs1, ← hs2, ← hs3] at h
      norm_num at h ⊢
      linarith
    have hinf13 : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ 13 ≤ p)).Infinite := by
      have h1 : ({p : ℕ | Nat.Prime p} \ {p : ℕ | p < 13}).Infinite :=
        Nat.infinite_setOf_prime.diff (Set.finite_lt_nat 13)
      refine h1.mono ?_
      intro x hx
      simp only [Set.mem_diff, Set.mem_setOf_eq] at hx ⊢
      exact ⟨hx.1, by omega⟩
    have hpos13 : ∀ x : ℕ, (Nat.Prime x ∧ 13 ≤ x) → 0 < x := fun x hx => hx.1.pos
    have hU13 : ∀ p ∈ U, Nat.Prime p ∧ 13 ≤ p := by
      intro p hp
      have e1 := Finset.mem_erase.mp hp
      have e2 := Finset.mem_erase.mp e1.2
      have e3 := Finset.mem_erase.mp e2.2
      have hpP : p ∈ P := e3.2
      refine ⟨hP p hpP, ?_⟩
      have h2le : 2 ≤ p := (hP p hpP).two_le
      by_contra hlt
      push_neg at hlt
      interval_cases p
      · exact absurd rfl e3.1
      · exact h3 hpP
      · exact absurd (hP _ hpP) (by norm_num)
      · exact absurd rfl e2.1
      · exact absurd (hP _ hpP) (by norm_num)
      · exact absurd rfl e1.1
      · exact absurd (hP _ hpP) (by norm_num)
      · exact absurd (hP _ hpP) (by norm_num)
      · exact absurd (hP _ hpP) (by norm_num)
      · exact h11 hpP
      · exact absurd (hP _ hpP) (by norm_num)
    have hb := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ 13 ≤ p) hinf13 hpos13
      2 U hcardU hU13
    have hnth : Nat.nth (fun p : ℕ => Nat.Prime p ∧ 13 ≤ p) 0 = 13 ∧
        Nat.nth (fun p : ℕ => Nat.Prime p ∧ 13 ≤ p) 1 = 17 := by
      refine ⟨?_, ?_⟩ <;> exact nth_of_count _ _ _ (by norm_num) (by decide)
    have hsum2 : ∑ i ∈ Finset.range 2,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 13 ≤ p) i : ℕ) : ℚ)⁻¹ = 1 / 13 + 1 / 17 := by
      obtain ⟨w0, w1⟩ := hnth
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [w1, w0]
      norm_num
    rw [hsum2] at hb
    norm_num at hb
    linarith
  have h11a : (11 : ℕ) ∈ P.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h11⟩
  have h11b : (11 : ℕ) ∈ (P.erase 2).erase 5 := Finset.mem_erase.mpr ⟨by norm_num, h11a⟩
  have h11c : (11 : ℕ) ∈ ((P.erase 2).erase 5).erase 7 := Finset.mem_erase.mpr ⟨by norm_num, h11b⟩
  set R := (((P.erase 2).erase 5).erase 7).erase 11 with hRdef
  have hcardR : R.card = 1 := by
    have g7 : (7 : ℕ) ∈ (P.erase 2).erase 5 :=
      Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, h7⟩⟩
    have g5 : (5 : ℕ) ∈ P.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h5⟩
    rw [hRdef, Finset.card_erase_of_mem h11c, Finset.card_erase_of_mem g7,
      Finset.card_erase_of_mem g5, Finset.card_erase_of_mem h2, hcard]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcardR
  have hqR : q ∈ R := by rw [hq]; simp
  have f1 := Finset.mem_erase.mp hqR
  have f2 := Finset.mem_erase.mp f1.2
  have f3 := Finset.mem_erase.mp f2.2
  have f4 := Finset.mem_erase.mp f3.2
  have hqP : q ∈ P := f4.2
  have hqprime : Nat.Prime q := hP q hqP
  have hq13 : 13 ≤ q := by
    have h2le : 2 ≤ q := hqprime.two_le
    by_contra hlt
    push_neg at hlt
    interval_cases q
    · exact absurd rfl f4.1
    · exact h3 hqP
    · exact absurd hqprime (by norm_num)
    · exact absurd rfl f3.1
    · exact absurd hqprime (by norm_num)
    · exact absurd rfl f2.1
    · exact absurd hqprime (by norm_num)
    · exact absurd hqprime (by norm_num)
    · exact absurd hqprime (by norm_num)
    · exact absurd rfl f1.1
    · exact absurd hqprime (by norm_num)
  refine ⟨q, hqprime, hq13, ?_⟩
  ext p
  constructor
  · intro hp
    by_cases hmem : p ∈ ({2, 5, 7, 11} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with h' | h' | h' | h' <;> subst h' <;> simp
    · have hpR : p ∈ R := by
        rw [hRdef]
        have g1 : p ≠ 11 := fun hpe => hmem (by simp [hpe])
        have g2 : p ≠ 7 := fun hpe => hmem (by simp [hpe])
        have g3 : p ≠ 5 := fun hpe => hmem (by simp [hpe])
        have g4 : p ≠ 2 := fun hpe => hmem (by simp [hpe])
        exact Finset.mem_erase.mpr ⟨g1, Finset.mem_erase.mpr ⟨g2,
          Finset.mem_erase.mpr ⟨g3, Finset.mem_erase.mpr ⟨g4, hp⟩⟩⟩⟩
      have hpq : p ∈ ({q} : Finset ℕ) := by rw [← hq]; exact hpR
      simp only [Finset.mem_singleton] at hpq
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (Or.inr (Or.inr (Or.inr hpq)))
  · intro hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h' | h' | h' | h' | h'
    · rw [h']; exact h2
    · rw [h']; exact h5
    · rw [h']; exact h7
    · rw [h']; exact h11
    · rw [h']; exact hqP
-- simp.AI include end: five_prime_770_family_structure
theorem five_prime_770_q_eq_thirteen (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card = 5) (h3 : (3 : ℕ) ∉ P) (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) :
    ∃ q : ℕ, Nat.Prime q ∧ q = 13 ∧ P = {2, 5, 7, 11, 13} := by
  obtain ⟨q, hq, hq13, rfl⟩ := five_prime_770_family_structure P hP hcard h3 h
  have hq2 : (2 : ℕ) ≠ q := by omega
  have hq5 : (5 : ℕ) ≠ q := by omega
  have hq7 : (7 : ℕ) ≠ q := by omega
  have hq11 : (11 : ℕ) ≠ q := by omega
  have hsum : (∑ p ∈ ({2, 5, 7, 11, q} : Finset ℕ), (p : ℚ)⁻¹)
      = (719 : ℚ) / 770 + (q : ℚ)⁻¹ := by
    rw [Finset.sum_insert (by simp [hq2]), Finset.sum_insert (by simp [hq5]),
      Finset.sum_insert (by simp [hq7]), Finset.sum_insert (by simp [hq11]),
      Finset.sum_singleton]
    norm_num
    ring
  have hqle15 : q ≤ 15 := by
    by_contra hgt
    push_neg at hgt
    have hqne16 : q ≠ 16 := by
      intro he
      subst q
      norm_num at hq
    have hq17 : 17 ≤ q := by omega
    have hle' : (1 : ℚ) / (q : ℚ) ≤ (1 : ℚ) / 17 := by
      exact one_div_le_one_div_of_le (α := ℚ) (a := 17) (b := (q : ℚ))
        (by norm_num) (by exact_mod_cast hq17)
    have hle : (q : ℚ)⁻¹ ≤ (17 : ℚ)⁻¹ := by simpa [one_div] using hle'
    have hbig : (1 : ℚ) < (719 : ℚ) / 770 + (q : ℚ)⁻¹ := by
      rwa [← hsum]
    have hlt : (719 : ℚ) / 770 + (q : ℚ)⁻¹ < 1 := by
      calc (719 : ℚ) / 770 + (q : ℚ)⁻¹
          ≤ (719 : ℚ) / 770 + (17 : ℚ)⁻¹ := by linarith
        _ < 1 := by norm_num
    linarith
  have hqeq : q = 13 := by
    interval_cases q
    · rfl
    · norm_num at hq
    · norm_num at hq
  subst q
  exact ⟨13, by norm_num, rfl, rfl⟩
-- simp.AI include end: five_prime_770_q_eq_thirteen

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
theorem primeFactors_10117 : (10117 : ℕ).primeFactors = {67, 151} := by
  rw [← Nat.toFinset_factors]
  norm_num

theorem no_cycle_card_five_without_three (M N : ℕ)
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardM : M.primeFactors.card = 5)
    (h3 : (3 : ℕ) ∉ M.primeFactors)
    (hexcess : 1 < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) : False := by
  have hP : ∀ p ∈ M.primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  obtain ⟨q, hq, hqeq, hPset⟩ :=
    five_prime_770_q_eq_thirteen M.primeFactors hP hcardM h3 hexcess
  subst q
  have hM10010 : M = 10010 := by
    rw [prod_primeFactors_squarefree M hsqM, hPset]
    norm_num
  have hPset10010 : (10010 : ℕ).primeFactors = {2, 5, 7, 11, 13} := by
    simpa [hM10010] using hPset
  rw [hM10010] at hMN hNM
  have hN10117 : N = 10117 := by
    rw [← hMN, hPset10010]
    norm_num
  rw [hN10117] at hNM
  rw [primeFactors_10117] at hNM
  norm_num at hNM
-- simp.AI include end: no_cycle_card_five_without_three
theorem cycle_card_five_excess_dichotomy (M N : ℕ)
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardM : M.primeFactors.card = 5)
    (hexcess : 1 < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) :
    (3 : ℕ) ∈ M.primeFactors := by
  by_contra h3
  exact no_cycle_card_five_without_three M N hM hN hcop hsqM hsqN
    hMN hNM hcardM h3 hexcess
-- simp.AI include end: cycle_card_five_excess_dichotomy
theorem cycle_card_five_excess_contains_three (M N : ℕ)
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardM : M.primeFactors.card = 5)
    (hexcess : 1 < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) :
    (2 : ℕ) ∈ M.primeFactors ∧ (3 : ℕ) ∈ M.primeFactors := by
  exact ⟨cycle_card_five_excess_contains_two M N hM hN hcop hsqM hsqN
      hMN hNM hcardM hexcess,
    cycle_card_five_excess_dichotomy M N hM hN hcop hsqM hsqN
      hMN hNM hcardM hexcess⟩
