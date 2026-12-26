import Mathlib

-- simp.AI include begin: four_prime_excess_split sha256=d631c8cd06686f81fdeaf5502a9d4df158b2800b37bfb49915ac1c314f5ea768
-- simp.AI include begin: four_prime_recip_contains_two_three sha256=578e1d8790f7e7f21da5dc4f13d7068c96a1e8efc9d9ed7be444d6406a6423cd
-- dependencies staged first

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
theorem four_prime_recip_contains_two_three (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card = 4) (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) :
    (2 : ℕ) ∈ P ∧ (3 : ℕ) ∈ P := by
  have hinfOdd : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  have hposOdd : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hinfBig : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    have h2 : (({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)) \ ({3} : Set ℕ)).Infinite :=
      h1.diff (Set.finite_singleton 3)
    refine h2.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have hposBig : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2 ∧ x ≠ 3) → 0 < x := fun x hx => hx.1.pos
  have h2mem : (2 : ℕ) ∈ P := by
    by_contra h2not
    have hT : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 :=
      fun p hp => ⟨hP p hp, fun hpe => h2not (hpe ▸ hp)⟩
    have hb := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinfOdd hposOdd P.card P rfl hT
    have hsum4 : ∑ i ∈ Finset.range P.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
          = 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 := by
      rw [hcard]
      obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [w3, w2, w1, w0]
      norm_num
    rw [hsum4] at hb
    norm_num at hb
    linarith
  refine ⟨h2mem, ?_⟩
  by_contra h3not
  have hcardT : (P.erase 2).card = 3 := by
    rw [Finset.card_erase_of_mem h2mem, hcard]
  have hT : ∀ p ∈ P.erase 2, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    have hpP : p ∈ P := Finset.mem_of_mem_erase hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    exact ⟨hP p hpP, hp2, fun h3 => h3not (h3 ▸ hpP)⟩
  have hb := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) hinfBig hposBig
    (P.erase 2).card (P.erase 2) rfl hT
  have hsum3 : ∑ i ∈ Finset.range (P.erase 2).card,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) i : ℕ) : ℚ)⁻¹
        = 1 / 5 + 1 / 7 + 1 / 11 := by
    rw [hcardT]
    have n0 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) 0 = 5 :=
      nth_of_count _ _ _ (by decide) (by decide)
    have n1 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) 1 = 7 :=
      nth_of_count _ _ _ (by decide) (by decide)
    have n2 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) 2 = 11 :=
      nth_of_count _ _ _ (by decide) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [n2, n1, n0]
    norm_num
  rw [hsum3] at hb
  have hsplit : ∑ p ∈ P, (p : ℚ)⁻¹ = (2 : ℚ)⁻¹ + ∑ p ∈ P.erase 2, (p : ℚ)⁻¹ :=
    (Finset.add_sum_erase P (fun p : ℕ => (p : ℚ)⁻¹) h2mem).symm
  rw [hsplit] at h
  norm_num at hb
  linarith
-- simp.AI include end: four_prime_recip_contains_two_three

theorem four_prime_excess_split (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hcard : P.card = 4)
    (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ P = {2, 3, p, q} := by
  obtain ⟨h2, h3⟩ := four_prime_recip_contains_two_three P hP hcard h
  have hsub : ({2, 3} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h2
    · exact h3
  have heq : P \ ({2, 3} : Finset ℕ) = (P.erase 2).erase 3 := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    tauto
  have hc1 : (P.erase 2).card = 3 := by
    rw [Finset.card_erase_of_mem h2, hcard]
  have hc2 : ((P.erase 2).erase 3).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, h3⟩), hc1]
  have hcd : (P \ {2, 3}).card = 2 := by
    rw [heq]; exact hc2
  obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp hcd
  have hpP : p ∈ P := by
    have hmem : p ∈ P \ {2, 3} := by rw [hset]; simp
    exact (Finset.mem_sdiff.mp hmem).1
  have hqP : q ∈ P := by
    have hmem : q ∈ P \ {2, 3} := by rw [hset]; simp
    exact (Finset.mem_sdiff.mp hmem).1
  refine ⟨p, q, hP p hpP, hP q hqP, hpq, ?_⟩
  ext x
  constructor
  · intro hxP
    by_cases hmem : x ∈ ({2, 3} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> simp
    · have hx : x ∈ P \ {2, 3} := Finset.mem_sdiff.mpr ⟨hxP, hmem⟩
      rw [hset] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h2
    · exact h3
    · exact hpP
    · exact hqP
-- simp.AI include end: four_prime_excess_split

theorem card_four_excess_classification_correct (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card = 4) (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) :
    (∃ q : ℕ, Nat.Prime q ∧ 7 ≤ q ∧ P = {2, 3, 5, q}) ∨
      (∃ q : ℕ, Nat.Prime q ∧ 11 ≤ q ∧ P = {2, 3, 7, q}) ∨ P = {2, 3, 11, 13} := by
  obtain ⟨p, q, hp, hq, hpq, hEq⟩ := four_prime_excess_split P hP hcard h
  have c4 : ({2, 3, p, q} : Finset ℕ).card = 4 := by rw [← hEq]; exact hcard
  have h3card : ∀ (a b c : ℕ), ({a, b, c} : Finset ℕ).card ≤ 3 := by
    intro a b c
    have t1 := Finset.card_insert_le a ({b, c} : Finset ℕ)
    have t2 := Finset.card_insert_le b ({c} : Finset ℕ)
    have t3 := Finset.card_insert_le c (∅ : Finset ℕ)
    have t4 : ({c} : Finset ℕ).card ≤ 1 := by simpa using t3
    omega
  have n2 : (2 : ℕ) ∉ ({3, p, q} : Finset ℕ) := by
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have he : ({2, 3, p, q} : Finset ℕ) = {3, p, q} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact hm
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    rw [he] at c4
    have := h3card 3 p q
    omega
  have n3 : (3 : ℕ) ∉ ({p, q} : Finset ℕ) := by
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have he : ({2, 3, p, q} : Finset ℕ) = {2, p, q} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr hm
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    rw [he] at c4
    have := h3card 2 p q
    omega
  have hsumP : (1 : ℚ) < 1 / 2 + 1 / 3 + (p : ℚ)⁻¹ + (q : ℚ)⁻¹ := by
    have h' := h
    rw [hEq] at h'
    rw [Finset.sum_insert n2, Finset.sum_insert n3, Finset.sum_insert (by simp [hpq]),
      Finset.sum_singleton] at h'
    linarith
  have hp5 : 5 ≤ p := by
    have h2 : p ≠ 2 := by
      intro hh; exact n2 (by rw [hh]; simp)
    have h3 : p ≠ 3 := by
      intro hh; exact n3 (by rw [hh]; simp)
    have h4 : p ≠ 4 := by
      intro hh; rw [hh] at hp; norm_num at hp
    have := hp.two_le
    omega
  have hq5 : 5 ≤ q := by
    have h2 : q ≠ 2 := by
      intro hh; exact n2 (by rw [hh]; simp)
    have h3 : q ≠ 3 := by
      intro hh; exact n3 (by rw [hh]; simp)
    have h4 : q ≠ 4 := by
      intro hh; rw [hh] at hq; norm_num at hq
    have := hq.two_le
    omega
  have key : ∀ r s : ℕ, Nat.Prime r → Nat.Prime s → 5 ≤ r → r < s →
      (1 : ℚ) < 1 / 2 + 1 / 3 + (r : ℚ)⁻¹ + (s : ℚ)⁻¹ →
      (r = 5 ∧ 7 ≤ s) ∨ (r = 7 ∧ 11 ≤ s) ∨ (r = 11 ∧ s = 13) := by
    intro r s hr hsr hr5 hrs hsumrs
    have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (show 0 < r by omega)
    have hspos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
    have hr11 : r ≤ 11 := by
      by_contra hcon
      push_neg at hcon
      have hr12 : r ≠ 12 := by
        intro hh; rw [hh] at hr; norm_num at hr
      have hr13 : 13 ≤ r := by omega
      have h1 : (s : ℚ)⁻¹ ≤ (r : ℚ)⁻¹ := by
        have hle : (r : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show r ≤ s by omega)
        simpa using one_div_le_one_div_of_le hrpos hle
      have h2 : (r : ℚ)⁻¹ ≤ 1 / 13 := by
        have hle : (13 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr13
        simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 13) hle
      have h4 : (1 : ℚ) < 1 / 2 + 1 / 3 + 1 / 13 + 1 / 13 := by linarith
      norm_num at h4
    have hr_cases : r = 5 ∨ r = 7 ∨ r = 11 := by
      have hr6 : r ≠ 6 := by intro hh; rw [hh] at hr; norm_num at hr
      have hr8 : r ≠ 8 := by intro hh; rw [hh] at hr; norm_num at hr
      have hr9 : r ≠ 9 := by intro hh; rw [hh] at hr; norm_num at hr
      have hr10 : r ≠ 10 := by intro hh; rw [hh] at hr; norm_num at hr
      omega
    rcases hr_cases with rfl | rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      have hs6 : s ≠ 6 := by
        intro hh; rw [hh] at hsr; norm_num at hsr
      omega
    · right; left
      refine ⟨rfl, ?_⟩
      have hs8 : s ≠ 8 := by intro hh; rw [hh] at hsr; norm_num at hsr
      have hs9 : s ≠ 9 := by intro hh; rw [hh] at hsr; norm_num at hsr
      have hs10 : s ≠ 10 := by intro hh; rw [hh] at hsr; norm_num at hsr
      omega
    · right; right
      refine ⟨rfl, ?_⟩
      have hbound : (s : ℚ) < 14 := by
        have hq1 : (5 : ℚ) / 66 < (s : ℚ)⁻¹ := by linarith
        have hq2 : (5 : ℚ) * (s : ℚ) < 66 := by
          have hh := mul_lt_mul_of_pos_right hq1 hspos
          rw [inv_mul_cancel₀ (ne_of_gt hspos)] at hh
          have he : ((5 : ℚ) / 66) * (s : ℚ) = (5 * (s : ℚ)) / 66 := by ring
          rw [he] at hh
          have h4 : (5 : ℚ) * (s : ℚ) < 1 * 66 :=
            (div_lt_iff₀ (by norm_num : (0 : ℚ) < 66)).mp hh
          linarith
        nlinarith [hq2]
      have hsb : s < 14 := by exact_mod_cast hbound
      have hs12 : s ≠ 12 := by intro hh; rw [hh] at hsr; norm_num at hsr
      omega
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hk := key p q hp hq hp5 hlt hsumP
    rcases hk with ⟨rfl, hs7⟩ | ⟨rfl, hs11⟩ | ⟨rfl, hs13⟩
    · left; exact ⟨q, hq, hs7, hEq⟩
    · right; left; exact ⟨q, hq, hs11, hEq⟩
    · right; right; rw [hEq, hs13]
  · have hsumP' : (1 : ℚ) < 1 / 2 + 1 / 3 + (q : ℚ)⁻¹ + (p : ℚ)⁻¹ := by linarith
    have hk := key q p hq hp hq5 hgt hsumP'
    rcases hk with ⟨rfl, hp7⟩ | ⟨rfl, hp11⟩ | ⟨rfl, hp13⟩
    · left
      refine ⟨p, hp, hp7, ?_⟩
      rw [hEq]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · right; left
      refine ⟨p, hp, hp11, ?_⟩
      rw [hEq]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · right; right
      rw [hEq, hp13]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
