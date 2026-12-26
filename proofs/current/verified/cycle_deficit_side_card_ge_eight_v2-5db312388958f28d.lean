import Mathlib

open Finset

-- simp.AI include begin: cycle_card_sum_ge_seventeen sha256=f99084e5e824e16b3272bd783bf2126143874f27adec1bb34ae8d7254d9d428d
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

-- simp.AI include begin: cycle_side_primes_disjoint sha256=fec95deba84ab27a73e7b77b608e80235a78488db6d37ceec5b478469124c353
theorem cycle_side_primes_disjoint (M N : ℕ) (hcop : Nat.Coprime M N) : Disjoint M.primeFactors N.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpM hpN
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpM
  have hdM : p ∣ M := Nat.dvd_of_mem_primeFactors hpM
  have hdN : p ∣ N := Nat.dvd_of_mem_primeFactors hpN
  have hg : p ∣ Nat.gcd M N := Nat.dvd_gcd hdM hdN
  have h1 : Nat.gcd M N = 1 := hcop
  rw [h1] at hg
  have h2 : p = 1 := Nat.dvd_one.mp hg
  have h3 : 2 ≤ p := hpprime.two_le
  omega
-- simp.AI include end: cycle_side_primes_disjoint

theorem cycle_card_sum_ge_seventeen (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hMsq : Squarefree M) (hNsq : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) :
    17 ≤ M.primeFactors.card + N.primeFactors.card := by
  have hu : 17 ≤ (M.primeFactors ∪ N.primeFactors).card :=
    cycle_union_card_ge_seventeen M N hM hN hMsq hNsq hcop hMN hNM
  have hd : Disjoint M.primeFactors N.primeFactors :=
    cycle_side_primes_disjoint M N hcop
  rw [Finset.card_union_of_disjoint hd] at hu
  exact hu
-- simp.AI include end: cycle_card_sum_ge_seventeen

-- simp.AI include begin: odd_excess_card_ge_nine sha256=a53e5c199780f48510367cf1d2a7ac06ad7d8b66c38d49eeb92423d770d54bf6
-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
theorem odd_excess_card_ge_nine (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    (h : (1 : ℚ) < ∑ p ∈ S, (p : ℚ)⁻¹) : 9 ≤ S.card := by
  by_contra hlt
  have hcardle : S.card ≤ 8 := by omega
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos S.card S rfl hS
  have h2le : ∑ i ∈ Finset.range S.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 8,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcardle)
      (fun i _ _ => by positivity)
  have h3 : ∑ i ∈ Finset.range 8,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 1 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  linarith
-- simp.AI include end: odd_excess_card_ge_nine

-- simp.AI include begin: cycle_uses_recip_excess sha256=57b416a2fce592ea0fd2738a572ee507ce653e4e4ef07e284b2c9f93fc6b6395
-- goal: cycle_uses_recip_excess

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem cycle_uses_recip_excess (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hM' : Squarefree M)
    (hN' : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hlt : M < N) :
    (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  have h := inv_sum_eq_div M hM hM'
  rw [hMN] at h
  rw [h]
  have hMpos : (0 : ℚ) < (M : ℚ) := by positivity
  rw [one_lt_div hMpos]
  exact_mod_cast hlt
-- simp.AI include end: cycle_uses_recip_excess

-- simp.AI include begin: card_ge_of_sum_ge_17_and_upper_nine sha256=0cd60242a3cbaa834fc72e1bbc8927e22dee5902293b5e000006e20b37808705
theorem card_ge_of_sum_ge_17_and_upper_nine (a b : ℕ) (h : a ≤ 9) (hsum : 17 ≤ a + b) : 8 ≤ b := by
  omega
-- simp.AI include end: card_ge_of_sum_ge_17_and_upper_nine

theorem cycle_deficit_side_card_ge_eight_v2 (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hlt : M < N) (hprimeM : ∀ p ∈ M.primeFactors, p ≠ 2) (hcardM : M.primeFactors.card ≤ 9) : 8 ≤ N.primeFactors.card := by
  have hsum : 17 ≤ M.primeFactors.card + N.primeFactors.card :=
    cycle_card_sum_ge_seventeen M N hM hN hcop hsqM hsqN hMN hNM
  have hex : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ :=
    cycle_uses_recip_excess M N hM hN hsqM hsqN hMN hNM hlt
  have hpr : ∀ p ∈ M.primeFactors, Nat.Prime p ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, hprimeM p hp⟩
  have h9 : 9 ≤ M.primeFactors.card := odd_excess_card_ge_nine M.primeFactors hpr hex
  exact card_ge_of_sum_ge_17_and_upper_nine M.primeFactors.card N.primeFactors.card hcardM (by omega)
