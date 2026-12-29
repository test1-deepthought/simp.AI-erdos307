import Mathlib

-- simp.AI include begin: no_small_squarefree_cycle_2000 sha256=b4535837878c63204944d89b3871c0041b1b22b639ba6edcae963c4286b2716b
-- placeholder line to create the source; declaration appended below

-- simp.AI include begin: cycle_union_card_ge_seventeen sha256=69f77e16b4dd34120a4793052c03bdf4c8496ac016a51884b18ad3ba7cb32528
-- simp.AI include begin: cycle_union_card_lower_bound sha256=0b975194a1e025b660d516b4f7158a70b52b4819f2abbc4ee9458ea22085460c
-- union cardinality lower bound for a coprime squarefree derivative cycle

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

-- simp.AI include begin: sum_inv_odd_prime_card_le_fifteen sha256=03c8e6ed17d25a89fb284ba330608a42c1461295151003ac0403ab0d8e22e10a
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

theorem cycle_union_card_lower_bound (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hMsq : Squarefree M) (hNsq : Squarefree N) (hcop : Nat.Coprime M N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    16 ≤ (M.primeFactors ∪ N.primeFactors).card := by
  set U := M.primeFactors ∪ N.primeFactors with hUdef
  by_contra hlt
  have hcard : U.card ≤ 15 := by omega
  have hprod : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = 1 :=
    (recip_sum_eq_div_of_cycle M N hM hN hMsq hNsq hMN hNM).2.2
  have hdisj : Disjoint M.primeFactors N.primeFactors := hcop.disjoint_primeFactors
  have hsum : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) + (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = ∑ p ∈ U, (p : ℚ)⁻¹ := by
    rw [hUdef, Finset.sum_union hdisj]
  have hprimeU : ∀ p ∈ U, Nat.Prime p := by
    intro p hp
    rw [hUdef, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primeFactors hp
  have hbound : ∑ p ∈ U, (p : ℚ)⁻¹ < 17 / 10 := by
    by_cases h2 : 2 ∈ U
    · have hb1 : ∑ p ∈ U.erase 2, (p : ℚ)⁻¹ < 6 / 5 := by
        refine sum_inv_odd_prime_card_le_fifteen (U.erase 2) ?_ ?_ ?_
        · intro p hp
          exact hprimeU p (Finset.mem_of_mem_erase hp)
        · intro p hp
          exact Finset.ne_of_mem_erase hp
        · have hce : (U.erase 2).card = U.card - 1 := Finset.card_erase_of_mem h2
          omega
      have hsplit : (∑ p ∈ U, (p : ℚ)⁻¹)
          = (2 : ℚ)⁻¹ + ∑ p ∈ U.erase 2, (p : ℚ)⁻¹ := by
        simpa using (Finset.add_sum_erase U (fun p : ℕ => (p : ℚ)⁻¹) h2).symm
      rw [hsplit]
      linarith
    · have hb2 : ∑ p ∈ U, (p : ℚ)⁻¹ < 6 / 5 :=
        sum_inv_odd_prime_card_le_fifteen U hprimeU
          (fun p hp hpe => h2 (hpe ▸ hp)) hcard
      linarith
  have hSnonneg : (0 : ℚ) ≤ ∑ p ∈ U, (p : ℚ)⁻¹ := by
    apply Finset.sum_nonneg
    intro p hp
    have := hprimeU p hp
    positivity
  have hsquare : 4 * ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹))
      ≤ ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) + (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)) ^ 2 := by
    nlinarith [sq_nonneg ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
      - (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹))]
  rw [hprod] at hsquare
  rw [hsum] at hsquare
  have hsq : (∑ p ∈ U, (p : ℚ)⁻¹) ^ 2 ≤ (17 / 10) ^ 2 := by
    nlinarith [hSnonneg, hbound]
  linarith
-- simp.AI include end: cycle_union_card_lower_bound

def Erdos307 : Prop := ∃ P Q : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ (∀ q ∈ Q, Nat.Prime q) ∧ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1


theorem sum_inv_odd_prime_card_le_sixteen (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card ≤ 16) :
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
      ≤ ∑ i ∈ Finset.range 16,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  have hw15 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 15 = 59 :=
    nth_of_count _ _ _ (by norm_num) (by decide)
  have h3 : ∑ i ∈ Finset.range 16,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 6 / 5 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hw15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  linarith

theorem cycle_union_card_ge_seventeen (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hMsq : Squarefree M) (hNsq : Squarefree N) (hcop : Nat.Coprime M N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    17 ≤ (M.primeFactors ∪ N.primeFactors).card := by
  set U := M.primeFactors ∪ N.primeFactors with hUdef
  by_contra hlt
  have hcard : U.card ≤ 16 := by omega
  have hprod : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = 1 :=
    (recip_sum_eq_div_of_cycle M N hM hN hMsq hNsq hMN hNM).2.2
  have hdisj : Disjoint M.primeFactors N.primeFactors := hcop.disjoint_primeFactors
  have hsum : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) + (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = ∑ p ∈ U, (p : ℚ)⁻¹ := by
    rw [hUdef, Finset.sum_union hdisj]
  have hprimeU : ∀ p ∈ U, Nat.Prime p := by
    intro p hp
    rw [hUdef, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primeFactors hp
  have hbound : ∑ p ∈ U, (p : ℚ)⁻¹ < 17 / 10 := by
    by_cases h2 : 2 ∈ U
    · have hb1 : ∑ p ∈ U.erase 2, (p : ℚ)⁻¹ < 6 / 5 := by
        refine sum_inv_odd_prime_card_le_sixteen (U.erase 2) ?_ ?_ ?_
        · intro p hp
          exact hprimeU p (Finset.mem_of_mem_erase hp)
        · intro p hp
          exact Finset.ne_of_mem_erase hp
        · have hce : (U.erase 2).card = U.card - 1 := Finset.card_erase_of_mem h2
          omega
      have hsplit : (∑ p ∈ U, (p : ℚ)⁻¹)
          = (2 : ℚ)⁻¹ + ∑ p ∈ U.erase 2, (p : ℚ)⁻¹ := by
        simpa using (Finset.add_sum_erase U (fun p : ℕ => (p : ℚ)⁻¹) h2).symm
      rw [hsplit]
      linarith
    · have hb2 : ∑ p ∈ U, (p : ℚ)⁻¹ < 6 / 5 :=
        sum_inv_odd_prime_card_le_sixteen U hprimeU
          (fun p hp hpe => h2 (hpe ▸ hp)) hcard
      linarith
  have hSnonneg : (0 : ℚ) ≤ ∑ p ∈ U, (p : ℚ)⁻¹ := by
    apply Finset.sum_nonneg
    intro p hp
    have := hprimeU p hp
    positivity
  have hsquare : 4 * ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹))
      ≤ ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) + (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)) ^ 2 := by
    nlinarith [sq_nonneg ((∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
      - (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹))]
  rw [hprod] at hsquare
  rw [hsum] at hsquare
  have hsq : (∑ p ∈ U, (p : ℚ)⁻¹) ^ 2 ≤ (17 / 10) ^ 2 :=
    pow_le_pow_left₀ hSnonneg (le_of_lt hbound) 2
  norm_num at hsquare hsq
  linarith
-- simp.AI include end: cycle_union_card_ge_seventeen

-- simp.AI include begin: prime_prod_ge_factorial sha256=337aa23c8a0b5f75d13fbd0bdf7620f61d65e0cfc495a824a521cf369b398b5f
theorem prime_prod_ge_factorial (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∏ i ∈ Finset.range s.card, (i + 2) ≤ ∏ p ∈ s, p := by
  classical
  set k := s.card with hk
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · have hs0 : s.card = 0 := by omega
    have hempty : s = ∅ := Finset.card_eq_zero.mp hs0
    simp [h0, hempty]
  let e := s.orderIsoOfFin hk.symm
  have he0 : 2 ≤ (e ⟨0, hpos⟩ : ℕ) := (hs _ (e ⟨0, hpos⟩).2).two_le
  have key : ∀ (i : ℕ) (hi : i < k), (e ⟨0, hpos⟩ : ℕ) + i ≤ (e ⟨i, hi⟩ : ℕ) := by
    intro i
    induction i with
    | zero => intro hi; simp
    | succ j ih =>
      intro hj
      have hj' : j < k := Nat.lt_of_succ_lt hj
      have hlt : (⟨j, hj'⟩ : Fin k) < ⟨j + 1, hj⟩ :=
        Fin.lt_def.mpr (Nat.lt_succ_self j)
      have hstep : (e ⟨j, hj'⟩ : ℕ) < (e ⟨j + 1, hj⟩ : ℕ) := e.strictMono hlt
      have hprev := ih hj'
      omega
  have hterm : ∀ i : Fin k, (i : ℕ) + 2 ≤ (e i : ℕ) := by
    intro i
    have h := key (i : ℕ) i.2
    have hR : (⟨(i : ℕ), i.2⟩ : Fin k) = i := Fin.ext rfl
    rw [hR] at h
    have h1 : (i : ℕ) + 2 ≤ (e ⟨0, hpos⟩ : ℕ) + (i : ℕ) := by omega
    exact le_trans h1 h
  have hle : ∏ i : Fin k, ((i : ℕ) + 2) ≤ ∏ i : Fin k, (e i : ℕ) := by
    apply Finset.prod_le_prod
    intro i _
    exact hterm i
  have hre : ∏ p ∈ s, p = ∏ i : Fin k, (e i : ℕ) := by
    rw [← Finset.prod_coe_sort s (fun x : ℕ => x)]
    exact Fintype.prod_equiv e.symm.toEquiv (fun x : ↥s => (x : ℕ))
      (fun i : Fin k => (e i : ℕ)) (by intro x; simp)
  rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ => i + 2) k]
  rw [hre]
  exact hle
-- simp.AI include end: prime_prod_ge_factorial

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

-- simp.AI include begin: card_le_log_two_of_primeFactors sha256=7031b5525bda29f83e052ab8808fe597b3c118689d15d1375f50786c3d4d669b
theorem card_le_log_two_of_primeFactors (N : ℕ) (hN : 2 ≤ N) : 2 ^ N.primeFactors.card ≤ N := by
  have hdvd : ∏ p ∈ N.primeFactors, p ∣ N := Nat.prod_primeFactors_dvd N
  have hle : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd (by omega) hdvd
  have h2 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    have := Finset.prod_le_prod (s := N.primeFactors) (f := fun _ => 2) (g := fun p => p)
      (fun p hp => Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp))
    simpa [Finset.prod_const] using this
  exact le_trans h2 hle
-- simp.AI include end: card_le_log_two_of_primeFactors

theorem no_small_squarefree_cycle_2000 :
    ∀ M : ℕ, 2 ≤ M → M ≤ 2000 → Squarefree M → ∀ N : ℕ,
      N = (∑ p ∈ M.primeFactors, M / p) → Squarefree N →
      Nat.Coprime M N → (∑ q ∈ N.primeFactors, N / q) = M → False := by
  intro M hM2 hMle hsqM N hN hsqN hcop hNM
  have hN2 : 2 ≤ N := by
    rcases Nat.lt_or_ge N 2 with hlt | hge
    · have hNne : N ≠ 0 := hsqN.ne_zero
      have hN1 : N = 1 := by omega
      subst hN1
      rw [Nat.primeFactors_one] at hNM
      simp at hNM
      omega
    · exact hge
  have hunion : 17 ≤ (M.primeFactors ∪ N.primeFactors).card :=
    cycle_union_card_ge_seventeen M N hM2 hN2 hsqM hsqN hcop hN.symm hNM
  have hSprime : ∀ p ∈ M.primeFactors ∪ N.primeFactors, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors h
  have hfact := prime_prod_ge_factorial (M.primeFactors ∪ N.primeFactors) hSprime
  have hmono : ∏ i ∈ Finset.range 17, (i + 2)
      ≤ ∏ i ∈ Finset.range (M.primeFactors ∪ N.primeFactors).card, (i + 2) := by
    have key : ∀ a b : ℕ, a ≤ b →
        ∏ i ∈ Finset.range a, (i + 2) ≤ ∏ i ∈ Finset.range b, (i + 2) := by
      intro a b
      induction b with
      | zero =>
          intro hab
          have ha0 : a = 0 := by omega
          subst ha0
          exact le_refl _
      | succ b ih =>
          intro hab
          rcases Nat.lt_or_ge a (b + 1) with hlt | hge
          · have hab' : a ≤ b := by omega
            calc ∏ i ∈ Finset.range a, (i + 2)
                ≤ ∏ i ∈ Finset.range b, (i + 2) := ih hab'
              _ ≤ (∏ i ∈ Finset.range b, (i + 2)) * (b + 2) := by
                  have hb : (1 : ℕ) ≤ b + 2 := by omega
                  calc ∏ i ∈ Finset.range b, (i + 2)
                      = (∏ i ∈ Finset.range b, (i + 2)) * 1 := by rw [mul_one]
                    _ ≤ (∏ i ∈ Finset.range b, (i + 2)) * (b + 2) :=
                        Nat.mul_le_mul_left (∏ i ∈ Finset.range b, (i + 2)) hb
              _ = ∏ i ∈ Finset.range (b + 1), (i + 2) := by
                  rw [Finset.prod_range_succ]
          · have : a = b + 1 := by omega
            subst this
            exact le_refl _
    exact key 17 _ (by omega)
  have hdisj : Disjoint M.primeFactors N.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpM hpN
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpM
    have hg : p ∣ Nat.gcd M N :=
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpM) (Nat.dvd_of_mem_primeFactors hpN)
    have hg1 : Nat.gcd M N = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [hg1] at hg
    exact Nat.Prime.not_dvd_one hpprime hg
  have hprodMN : ∏ p ∈ M.primeFactors ∪ N.primeFactors, p = M * N := by
    rw [Finset.prod_union hdisj,
      ← prod_primeFactors_squarefree M hsqM, ← prod_primeFactors_squarefree N hsqN]
  have hcardM : M.primeFactors.card ≤ 10 := by
    have h1 := card_le_log_two_of_primeFactors M hM2
    have h2 : 2 ^ M.primeFactors.card < 2 ^ 11 :=
      lt_of_le_of_lt (le_trans h1 hMle) (by norm_num)
    have h3 : M.primeFactors.card < 11 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    omega
  have hNbound : N ≤ 10 * M := by
    have hstep : (∑ p ∈ M.primeFactors, M / p) ≤ ∑ _p ∈ M.primeFactors, M :=
      Finset.sum_le_sum (fun p _ => Nat.div_le_self M p)
    calc N = ∑ p ∈ M.primeFactors, M / p := hN
      _ ≤ ∑ _p ∈ M.primeFactors, M := hstep
      _ = M.primeFactors.card * M := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 10 * M := Nat.mul_le_mul_right M hcardM
  have hN20 : N ≤ 20000 := by
    calc N ≤ 10 * M := hNbound
      _ ≤ 10 * 2000 := Nat.mul_le_mul_left 10 hMle
      _ = 20000 := by norm_num
  have hMNle : M * N ≤ 40000000 := by
    calc M * N ≤ 2000 * 20000 := Nat.mul_le_mul hMle hN20
      _ = 40000000 := by norm_num
  have hbig : (40000000 : ℕ) < ∏ i ∈ Finset.range 17, (i + 2) := by decide
  have hge : (∏ i ∈ Finset.range 17, (i + 2)) ≤ M * N := by
    rw [← hprodMN]
    calc ∏ i ∈ Finset.range 17, (i + 2)
        ≤ ∏ i ∈ Finset.range (M.primeFactors ∪ N.primeFactors).card, (i + 2) := hmono
      _ ≤ ∏ p ∈ M.primeFactors ∪ N.primeFactors, p := hfact
  have hcontra : (∏ i ∈ Finset.range 17, (i + 2)) ≤ 40000000 := le_trans hge hMNle
  omega
-- simp.AI include end: no_small_squarefree_cycle_2000

theorem no_small_squarefree_cycle_10000 :
    ∀ M : ℕ, 2 ≤ M → M ≤ 10000 → Squarefree M → ∀ N : ℕ,
      N = (∑ p ∈ M.primeFactors, M / p) → Squarefree N →
      Nat.Coprime M N → (∑ q ∈ N.primeFactors, N / q) = M → False := by
  intro M hM2 hMle hsqM N hN hsqN hcop hNM
  have hN2 : 2 ≤ N := by
    rcases Nat.lt_or_ge N 2 with hlt | hge
    · have hNne : N ≠ 0 := hsqN.ne_zero
      have hN1 : N = 1 := by omega
      subst hN1
      rw [Nat.primeFactors_one] at hNM
      simp at hNM
      omega
    · exact hge
  have hunion : 17 ≤ (M.primeFactors ∪ N.primeFactors).card :=
    cycle_union_card_ge_seventeen M N hM2 hN2 hsqM hsqN hcop hN.symm hNM
  have hSprime : ∀ p ∈ M.primeFactors ∪ N.primeFactors, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors h
  have hfact := prime_prod_ge_factorial (M.primeFactors ∪ N.primeFactors) hSprime
  have hmono : ∏ i ∈ Finset.range 17, (i + 2)
      ≤ ∏ i ∈ Finset.range (M.primeFactors ∪ N.primeFactors).card, (i + 2) := by
    have key : ∀ a b : ℕ, a ≤ b →
        ∏ i ∈ Finset.range a, (i + 2) ≤ ∏ i ∈ Finset.range b, (i + 2) := by
      intro a b
      induction b with
      | zero =>
          intro hab
          have ha0 : a = 0 := by omega
          subst ha0
          exact le_refl _
      | succ b ih =>
          intro hab
          rcases Nat.lt_or_ge a (b + 1) with hlt | hge
          · have hab' : a ≤ b := by omega
            calc ∏ i ∈ Finset.range a, (i + 2)
                ≤ ∏ i ∈ Finset.range b, (i + 2) := ih hab'
              _ ≤ (∏ i ∈ Finset.range b, (i + 2)) * (b + 2) := by
                  have hb : (1 : ℕ) ≤ b + 2 := by omega
                  calc ∏ i ∈ Finset.range b, (i + 2)
                      = (∏ i ∈ Finset.range b, (i + 2)) * 1 := by rw [mul_one]
                    _ ≤ (∏ i ∈ Finset.range b, (i + 2)) * (b + 2) :=
                        Nat.mul_le_mul_left (∏ i ∈ Finset.range b, (i + 2)) hb
              _ = ∏ i ∈ Finset.range (b + 1), (i + 2) := by
                  rw [Finset.prod_range_succ]
          · have : a = b + 1 := by omega
            subst this
            exact le_refl _
    exact key 17 _ (by omega)
  have hdisj : Disjoint M.primeFactors N.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpM hpN
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpM
    have hg : p ∣ Nat.gcd M N :=
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpM) (Nat.dvd_of_mem_primeFactors hpN)
    have hg1 : Nat.gcd M N = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [hg1] at hg
    exact Nat.Prime.not_dvd_one hpprime hg
  have hprodMN : ∏ p ∈ M.primeFactors ∪ N.primeFactors, p = M * N := by
    rw [Finset.prod_union hdisj,
      ← prod_primeFactors_squarefree M hsqM, ← prod_primeFactors_squarefree N hsqN]
  have hcardM : M.primeFactors.card ≤ 13 := by
    have h1 := card_le_log_two_of_primeFactors M hM2
    have h2ltt : 2 ^ M.primeFactors.card < 2 ^ 14 := by
      have hle' : 2 ^ M.primeFactors.card ≤ M := h1
      have hmle14 : M < 2 ^ 14 := by
        norm_num
        omega
      omega
    have h3 : M.primeFactors.card < 14 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2ltt
    omega
  have hNbound : N ≤ 13 * M := by
    have hstep : (∑ p ∈ M.primeFactors, M / p) ≤ ∑ _p ∈ M.primeFactors, M :=
      Finset.sum_le_sum (fun p _ => Nat.div_le_self M p)
    calc N = ∑ p ∈ M.primeFactors, M / p := hN
      _ ≤ ∑ _p ∈ M.primeFactors, M := hstep
      _ = M.primeFactors.card * M := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 13 * M := Nat.mul_le_mul_right M hcardM
  have hN130 : N ≤ 130000 := by
    calc N ≤ 13 * M := hNbound
      _ ≤ 13 * 10000 := Nat.mul_le_mul_left 13 hMle
      _ = 130000 := by norm_num
  have hMNle : M * N ≤ 1300000000 := by
    calc M * N ≤ 10000 * 130000 := Nat.mul_le_mul hMle hN130
      _ = 1300000000 := by norm_num
  have hbig : (1300000000 : ℕ) < ∏ i ∈ Finset.range 17, (i + 2) := by decide
  have hge : (∏ i ∈ Finset.range 17, (i + 2)) ≤ M * N := by
    rw [← hprodMN]
    calc ∏ i ∈ Finset.range 17, (i + 2)
        ≤ ∏ i ∈ Finset.range (M.primeFactors ∪ N.primeFactors).card, (i + 2) := hmono
      _ ≤ ∏ p ∈ M.primeFactors ∪ N.primeFactors, p := hfact
  have hcontra : (∏ i ∈ Finset.range 17, (i + 2)) ≤ 1300000000 := le_trans hge hMNle
  omega
