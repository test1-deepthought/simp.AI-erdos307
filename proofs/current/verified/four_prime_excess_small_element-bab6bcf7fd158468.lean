import Mathlib

-- dependencies staged first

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

theorem four_prime_excess_small_element (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card = 4) (h : 1 < ∑ p ∈ P, (p : ℚ)⁻¹) :
    (5 : ℕ) ∈ P ∨ (7 : ℕ) ∈ P ∨ (11 : ℕ) ∈ P := by
  obtain ⟨h2, h3⟩ := four_prime_recip_contains_two_three P hP hcard h
  have h3mem : (3 : ℕ) ∈ P.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h3⟩
  have hcardT : ((P.erase 2).erase 3).card = 2 := by
    rw [Finset.card_erase_of_mem h3mem, Finset.card_erase_of_mem h2, hcard]
  obtain ⟨p, q, hpq, hTset⟩ := Finset.card_eq_two.mp hcardT
  have hpT : p ∈ (P.erase 2).erase 3 := by rw [hTset]; simp
  have hqT : q ∈ (P.erase 2).erase 3 := by rw [hTset]; simp
  have hpP : p ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpT)
  have hqP : q ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hqT)
  have hpprime : Nat.Prime p := hP p hpP
  have hqprime : Nat.Prime q := hP q hqP
  have hp2 : p ≠ 2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hpT)).1
  have hp3 : p ≠ 3 := (Finset.mem_erase.mp hpT).1
  have hq2 : q ≠ 2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hqT)).1
  have hq3 : q ≠ 3 := (Finset.mem_erase.mp hqT).1
  have hPset : P = ({2, 3, p, q} : Finset ℕ) := by
    have h1 : P.erase 2 = insert 3 {p, q} := by
      rw [← hTset]
      exact (Finset.insert_erase h3mem).symm
    rw [← Finset.insert_erase h2, h1]
  have hsum : ∑ x ∈ P, (x : ℚ)⁻¹
      = (2 : ℚ)⁻¹ + (3 : ℚ)⁻¹ + (p : ℚ)⁻¹ + (q : ℚ)⁻¹ := by
    rw [hPset]
    have e1 : (2 : ℕ) ∉ ({3, p, q} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by norm_num, fun hh => hp2 hh.symm, fun hh => hq2 hh.symm⟩
    have e2 : (3 : ℕ) ∉ ({p, q} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hh => hp3 hh.symm, fun hh => hq3 hh.symm⟩
    have e3 : p ∉ ({q} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      exact hpq
    rw [Finset.sum_insert e1, Finset.sum_insert e2, Finset.sum_insert e3,
      Finset.sum_singleton]
    ring
  rw [hsum] at h
  norm_num at h
  by_contra hcon
  simp only [not_or] at hcon
  have key : ∀ r : ℕ, Nat.Prime r → r ≠ 2 → r ≠ 3 → r ∈ P → 13 ≤ r := by
    intro r hr hr2 hr3 hrP
    by_contra hlt
    have h5 : 5 ≤ r := by
      by_contra hlt5
      have h445 : r = 2 ∨ r = 3 ∨ r = 4 := by
        have h2le := hr.two_le
        omega
      rcases h445 with h | h | h
      · exact hr2 h
      · exact hr3 h
      · rw [h] at hr
        exact absurd hr (by decide)
    have hmem : r ∈ ({5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h
    · exact hcon.1 (h ▸ hrP)
    · rw [h] at hr
      exact absurd hr (by decide)
    · exact hcon.2.1 (h ▸ hrP)
    · rw [h] at hr
      exact absurd hr (by decide)
    · rw [h] at hr
      exact absurd hr (by decide)
    · rw [h] at hr
      exact absurd hr (by decide)
    · exact hcon.2.2 (h ▸ hrP)
    · rw [h] at hr
      exact absurd hr (by decide)
  have hp13 : 13 ≤ p := key p hpprime hp2 hp3 hpP
  have hq13 : 13 ≤ q := key q hqprime hq2 hq3 hqP
  have hpinv : (p : ℚ)⁻¹ ≤ (13 : ℚ)⁻¹ := by
    have hle : (13 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp13
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hle
  have hqinv : (q : ℚ)⁻¹ ≤ (13 : ℚ)⁻¹ := by
    have hle : (13 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq13
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hle
  linarith
