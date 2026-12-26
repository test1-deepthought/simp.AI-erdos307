import Mathlib

-- simp.AI include begin: deficiency_stratum_succ_card_five_sevenfree sha256=bca7e24d8a47c75591185abaa9f1fcc654f7fdbcdd80ef13d0165105d28c9293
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

-- simp.AI include begin: excess_card_le_six_recip_lt_two sha256=d5b4fe9300e4bcd26fc8f3cfa35ca278f15e7c59e8d4f1ea21a9a5a100a86629
-- simp.AI include begin: nth_values sha256=95c9d37b42be5c3ac34b418dba01950bd9d24d2281e0cd2b95daab119a1380d7
theorem excess_card_le_six_recip_lt_two (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hS : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
    (hcard : M.primeFactors.card ≤ 6) :
    ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 2 := by
  set n := M.primeFactors.card with hn
  have hbound : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range n, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ :=
    sum_inv_le_nth Nat.Prime Nat.infinite_setOf_prime (fun x hx => Nat.Prime.pos hx)
      n M.primeFactors rfl (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hle6 : n ≤ 6 := hcard
  have hmono : ∑ i ∈ Finset.range n, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 6, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · intro x hx hx6
      positivity
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, _, _, _⟩, _⟩ := nth_values
  have hval : ∑ i ∈ Finset.range 6, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹
      = 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 := by
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5]
  have hlt : (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 : ℚ) < 2 := by norm_num
  linarith
-- simp.AI include end: excess_card_le_six_recip_lt_two

-- simp.AI include begin: deficiency_stratum_succ_card_four_sevenfree sha256=ece104eb92778bca4dde166c0d4d37211349206ebf977d48b8451cad81233e34
-- simp.AI include begin: nth_values sha256=95c9d37b42be5c3ac34b418dba01950bd9d24d2281e0cd2b95daab119a1380d7
theorem deficiency_stratum_succ_card_four_sevenfree (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hexcess : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
    (hcardN : N.primeFactors.card = 4) (hmin : ∀ q ∈ N.primeFactors, 7 ≤ q)
    (hcardM : M.primeFactors.card ≤ 6) :
    (∑ q ∈ N.primeFactors, N / q) < M := by
  classical
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
  have hS2 : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 2 :=
    excess_card_le_six_recip_lt_two M hM hsqM hexcess hcardM
  have hSM : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = (N : ℚ) / M := by
    have h := inv_sum_eq_div M hM hsqM
    rw [hMN] at h
    exact h
  have hN2M : (N : ℚ) < 2 * (M : ℚ) := by
    have h := hS2
    rw [hSM] at h
    rw [div_lt_iff₀ hMpos] at h
    linarith
  -- successor-side reciprocal envelope for a 7-free four-prime set
  set r : ℕ → Prop := fun p => Nat.Prime p ∧ 7 ≤ p with hr
  have hinf : (Set.ofPred r).Infinite := by
    have heq : Set.ofPred r = {p : ℕ | Nat.Prime p} \ {2, 3, 5} := by
      ext p
      simp only [Set.mem_setOf_eq, hr, Set.ofPred, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hp, h7⟩
        exact ⟨hp, by rintro (rfl | rfl | rfl) <;> norm_num at h7⟩
      · rintro ⟨hp, hnot⟩
        refine ⟨hp, ?_⟩
        by_contra h7
        have hple : p ≤ 6 := by omega
        have hne2 : p ≠ 2 := fun h => hnot (by simp [h])
        have hodd : Odd p := hp.odd_of_ne_two hne2
        obtain ⟨k, hk⟩ := hodd
        have ht : 2 ≤ p := hp.two_le
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        omega
    rw [heq]
    exact Nat.infinite_setOfPred_prime.diff (Set.toFinite _)
  have hv0 : Nat.nth r 0 = 7 := nth_of_count r 0 7 (by norm_num [hr]) (by decide)
  have hv1 : Nat.nth r 1 = 11 := nth_of_count r 1 11 (by norm_num [hr]) (by decide)
  have hv2 : Nat.nth r 2 = 13 := nth_of_count r 2 13 (by norm_num [hr]) (by decide)
  have hv3 : Nat.nth r 3 = 17 := nth_of_count r 3 17 (by norm_num [hr]) (by decide)
  have hSN : ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 4, ((Nat.nth r i : ℕ) : ℚ)⁻¹ :=
    sum_inv_le_nth r hinf (fun x hx => Nat.Prime.pos hx.1)
      4 N.primeFactors (by rw [hcardN])
      (fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, hmin q hq⟩)
  have hval : ∑ i ∈ Finset.range 4, ((Nat.nth r i : ℕ) : ℚ)⁻¹
      = 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 := by
    simp [Finset.sum_range_succ, hv0, hv1, hv2, hv3]
  have hDN : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ)
      = (N : ℚ) * ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
    have h := inv_sum_eq_div N hN hsqN
    have hNne : (N : ℚ) ≠ 0 := ne_of_gt hNpos
    rw [h, mul_div_cancel₀ _ hNne]
  have hnum : 2 * (1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 : ℚ) < 1 := by norm_num
  have hprod : (N : ℚ) * ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹
      ≤ (N : ℚ) * (1 / 7 + 1 / 11 + 1 / 13 + 1 / 17) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hNpos)
    calc ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹
        ≤ ∑ i ∈ Finset.range 4, ((Nat.nth r i : ℕ) : ℚ)⁻¹ := hSN
      _ = 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 := hval
  have hlt : (N : ℚ) * (1 / 7 + 1 / 11 + 1 / 13 + 1 / 17) < (M : ℚ) := by nlinarith
  have hfinal : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) < (M : ℚ) := by
    rw [hDN]; linarith
  exact_mod_cast hfinal
-- simp.AI include end: deficiency_stratum_succ_card_four_sevenfree
theorem deficiency_stratum_succ_card_five_sevenfree (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hexcess : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
    (hcardN : N.primeFactors.card = 5) (hmin : ∀ q ∈ N.primeFactors, 7 ≤ q)
    (hcardM : M.primeFactors.card ≤ 6) :
    (∑ q ∈ N.primeFactors, N / q) < M := by
  classical
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
  have hS2 : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 2 :=
    excess_card_le_six_recip_lt_two M hM hsqM hexcess hcardM
  have hSM : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = (N : ℚ) / M := by
    have h := inv_sum_eq_div M hM hsqM
    rw [hMN] at h
    exact h
  have hN2M : (N : ℚ) < 2 * (M : ℚ) := by
    have h := hS2
    rw [hSM] at h
    rw [div_lt_iff₀ hMpos] at h
    linarith
  set r : ℕ → Prop := fun p => Nat.Prime p ∧ 7 ≤ p with hr
  have hinf : (Set.ofPred r).Infinite := by
    have heq : Set.ofPred r = {p : ℕ | Nat.Prime p} \ {2, 3, 5} := by
      ext p
      simp only [hr, Set.ofPred, Set.mem_setOf_eq, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hp, h7⟩
        exact ⟨hp, by rintro (rfl | rfl | rfl) <;> norm_num at h7⟩
      · rintro ⟨hp, hnot⟩
        refine ⟨hp, ?_⟩
        by_contra h7
        have hple : p ≤ 6 := by omega
        have hne2 : p ≠ 2 := fun h => hnot (by simp [h])
        have hodd : Odd p := hp.odd_of_ne_two hne2
        obtain ⟨k, hk⟩ := hodd
        have ht : 2 ≤ p := hp.two_le
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        omega
    rw [heq]
    exact Nat.infinite_setOfPred_prime.diff (Set.toFinite _)
  have hv0 : Nat.nth r 0 = 7 := nth_of_count r 0 7 (by norm_num [hr]) (by decide)
  have hv1 : Nat.nth r 1 = 11 := nth_of_count r 1 11 (by norm_num [hr]) (by decide)
  have hv2 : Nat.nth r 2 = 13 := nth_of_count r 2 13 (by norm_num [hr]) (by decide)
  have hv3 : Nat.nth r 3 = 17 := nth_of_count r 3 17 (by norm_num [hr]) (by decide)
  have hv4 : Nat.nth r 4 = 19 := nth_of_count r 4 19 (by norm_num [hr]) (by decide)
  have hSN : ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 5, ((Nat.nth r i : ℕ) : ℚ)⁻¹ :=
    sum_inv_le_nth r hinf (fun x hx => Nat.Prime.pos hx.1)
      5 N.primeFactors (by rw [hcardN])
      (fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, hmin q hq⟩)
  have hval : ∑ i ∈ Finset.range 5, ((Nat.nth r i : ℕ) : ℚ)⁻¹
      = 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 := by
    simp [Finset.sum_range_succ, hv0, hv1, hv2, hv3, hv4]
  have hDN : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ)
      = (N : ℚ) * ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
    have h := inv_sum_eq_div N hN hsqN
    have hNne : (N : ℚ) ≠ 0 := ne_of_gt hNpos
    rw [h, mul_div_cancel₀ _ hNne]
  have hnum : 2 * (1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 : ℚ) < 1 := by norm_num
  have hprod : (N : ℚ) * ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹
      ≤ (N : ℚ) * (1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hNpos)
    calc ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹
        ≤ ∑ i ∈ Finset.range 5, ((Nat.nth r i : ℕ) : ℚ)⁻¹ := hSN
      _ = 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 := hval
  have hlt : (N : ℚ) * (1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19) < (M : ℚ) := by nlinarith
  have hfinal : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) < (M : ℚ) := by
    rw [hDN]; linarith
  exact_mod_cast hfinal
-- simp.AI include end: deficiency_stratum_succ_card_five_sevenfree

-- simp.AI include begin: deficiency_stratum_succ_card_six_cardM_le_six sha256=6327d9425ef9d18d6711ea37ad51171de044389784c9c5e7816d96a476c664ac
-- card-6 stratum of the two-step deficiency inequality

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem card_six_envelope_product_lt_one :
    (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 : ℚ) *
      (1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 : ℚ) < 1 := by
  norm_num
-- simp.AI include end: card_six_envelope_product_lt_one

-- simp.AI include begin: succ_card_ge_six_recip_sum_le sha256=ef5509956781596295f7738d36a856a25879af296e4c7125d15fd52ece3da034
theorem env_nth_seven (r : ℕ → Prop) [DecidablePred r] (hinf : (Set.ofPred r).Infinite)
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

theorem sum_inv_le_seven_card_five' (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (h7 : ∀ q ∈ S, 7 ≤ q)
    (hcard : S.card ≤ 5) :
    ∑ q ∈ S, (q : ℚ)⁻¹ ≤ 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 := by
  have hinf : (Set.ofPred (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x)).Infinite := by
    have h1 : ({x : ℕ | Nat.Prime x} \ {x : ℕ | x < 7}).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_lt_nat 7)
    refine Set.Infinite.mono ?_ h1
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_diff] at hx ⊢
    exact ⟨hx.1, by omega⟩
  have hpos : ∀ x, (Nat.Prime x ∧ 7 ≤ x) → 0 < x := by
    intro x hx; have := hx.1.two_le; omega
  have h := env_nth_seven (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) hinf hpos S.card S rfl
    (fun p hp => ⟨hS p hp, h7 p hp⟩)
  refine le_trans h ?_
  have key : ∀ (i m : ℕ), (Nat.Prime m ∧ 7 ≤ m) →
      Nat.count (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) m = i →
      Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) i = m := by
    intro i m hm hc
    rw [← hc]
    exact Nat.nth_count hm
  have hnth : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 0 = 7 ∧
      Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 1 = 11 ∧
      Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 2 = 13 ∧
      Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 3 = 17 ∧
      Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 4 = 19 :=
    ⟨key 0 7 (by decide) (by decide), key 1 11 (by decide) (by decide),
      key 2 13 (by decide) (by decide), key 3 17 (by decide) (by decide),
      key 4 19 (by decide) (by decide)⟩
  have hsub : Finset.range S.card ⊆ Finset.range 5 := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  have hmono : ∑ i ∈ Finset.range S.card, ((Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 5, ((Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
  refine le_trans hmono ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hnth.1, hnth.2.1, hnth.2.2.1,
    hnth.2.2.2.1, hnth.2.2.2.2, Nat.cast_ofNat]
  norm_num

theorem succ_card_ge_six_recip_sum_le (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (h7 : ∀ q ∈ S, 7 ≤ q)
    (hcard : 6 ≤ S.card) :
    ∑ q ∈ S, (q : ℚ)⁻¹ ≤ 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + (S.card : ℚ) * (1 / 23) - 1 / 23 := by
  have key : ∀ k : ℕ, ∀ (T : Finset ℕ), T.card = k → 6 ≤ k →
      (∀ q ∈ T, Nat.Prime q) → (∀ q ∈ T, 7 ≤ q) →
      ∑ q ∈ T, (q : ℚ)⁻¹ ≤ 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + (k : ℚ) * (1 / 23) - 1 / 23 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro T hTcard hk hT h7T
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.max' hne with hmdef
      have hmT : m ∈ T := Finset.max'_mem T hne
      have hle : ∀ x ∈ T, x ≤ m := fun x hx => Finset.le_max' T x hx
      have hcarderase : (T.erase m).card = k - 1 := by
        rw [Finset.card_erase_of_mem hmT, hTcard]
      have hT' : ∀ q ∈ T.erase m, Nat.Prime q := fun q hq => hT q (Finset.mem_of_mem_erase hq)
      have h7' : ∀ q ∈ T.erase m, 7 ≤ q := fun q hq => h7T q (Finset.mem_of_mem_erase hq)
      have hm7 : 7 ≤ m := h7T m hmT
      have hm23 : 23 ≤ m := by
        by_contra hlt
        have hmle : m ≤ 22 := by omega
        have hsub : T ⊆ (Finset.Icc 7 22).filter Nat.Prime := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨h7T x hx, le_trans (hle x hx) hmle⟩, hT x hx⟩
        have hc := Finset.card_le_card hsub
        have hc2 : ((Finset.Icc 7 22).filter Nat.Prime).card = 5 := by decide
        rw [hTcard] at hc
        omega
      have hinv_le : (m : ℚ)⁻¹ ≤ 1 / 23 := by
        have h1 : (23 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm23
        have h2 : (0 : ℚ) < 23 := by norm_num
        have := one_div_le_one_div_of_le h2 h1
        simpa using this
      have hsplit : (m : ℚ)⁻¹ + ∑ q ∈ T.erase m, (q : ℚ)⁻¹ = ∑ q ∈ T, (q : ℚ)⁻¹ :=
        Finset.add_sum_erase T (fun q : ℕ => (q : ℚ)⁻¹) hmT
      have hceraseQ : ((T.erase m).card : ℚ) = (k : ℚ) - 1 := by
        rw [hcarderase]
        have h1 : 1 ≤ k := by omega
        have h2 : ((k : ℕ) : ℚ) = ((k - 1 : ℕ) : ℚ) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel h1).symm
        linarith
      have hbound : ∑ q ∈ T.erase m, (q : ℚ)⁻¹
          ≤ 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + ((k : ℚ) - 1) * (1 / 23) - 1 / 23 := by
        rcases Nat.lt_or_ge (T.erase m).card 6 with hlt | hge
        · have h5 : (T.erase m).card ≤ 5 := by omega
          have hk5 := sum_inv_le_seven_card_five' (T.erase m) hT' h7' h5
          have hnn : (0 : ℚ) ≤ ((k : ℚ) - 1) * (1 / 23) - 1 / 23 := by
            have h1 : (1 : ℚ) ≤ (k : ℚ) - 1 := by
              have h2 : 2 ≤ k := by omega
              have h3 : ((2 : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast h2
              push_cast at h3; linarith
            nlinarith [show (0 : ℚ) < 1 / 23 by norm_num]
          linarith
        · have hrec := ih (k - 1) (by omega) (T.erase m) hcarderase (by omega) hT' h7'
          have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
            rw [← hcarderase]
            exact hceraseQ
          simpa only [hcast] using hrec
      rw [← hsplit]
      linarith [hinv_le, hbound]
  exact key S.card S rfl hcard hS h7
-- simp.AI include end: succ_card_ge_six_recip_sum_le

-- simp.AI include begin: succ_card_six_ge_seven_recip_sum_le sha256=bb73c6eb3ff16f50b8927f748876c094ae85643502b59ec62aec526224cac7df
-- card-6 7-free successor reciprocal envelope

-- simp.AI include begin: succ_card_ge_six_recip_sum_le sha256=ef5509956781596295f7738d36a856a25879af296e4c7125d15fd52ece3da034
theorem succ_card_six_ge_seven_recip_sum_le (N : ℕ) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hcard : N.primeFactors.card = 6) (h7 : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) ≤ 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 := by
  have hS : ∀ q ∈ N.primeFactors, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hinf : (Set.ofPred (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x)).Infinite := by
    have h1 : ({x : ℕ | Nat.Prime x} \ {x : ℕ | x < 7}).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_lt_nat 7)
    refine Set.Infinite.mono ?_ h1
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_diff] at hx ⊢
    exact ⟨hx.1, by omega⟩
  have hpos : ∀ x, (Nat.Prime x ∧ 7 ≤ x) → 0 < x := by
    intro x hx; have := hx.1.two_le; omega
  have h := env_nth_seven (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) hinf hpos N.primeFactors.card
    N.primeFactors rfl (fun p hp => ⟨hS p hp, h7 p hp⟩)
  refine le_trans h ?_
  have key : ∀ (i m : ℕ), (Nat.Prime m ∧ 7 ≤ m) →
      Nat.count (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) m = i →
      Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) i = m := by
    intro i m hm hc
    rw [← hc]
    exact Nat.nth_count hm
  have hnth0 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 0 = 7 :=
    key 0 7 (by decide) (by decide)
  have hnth1 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 1 = 11 :=
    key 1 11 (by decide) (by decide)
  have hnth2 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 2 = 13 :=
    key 2 13 (by decide) (by decide)
  have hnth3 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 3 = 17 :=
    key 3 17 (by decide) (by decide)
  have hnth4 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 4 = 19 :=
    key 4 19 (by decide) (by decide)
  have hnth5 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 5 = 23 :=
    key 5 23 (by decide) (by decide)
  rw [hcard]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hnth0, hnth1, hnth2, hnth3, hnth4,
    hnth5, Nat.cast_ofNat]
  norm_num
-- simp.AI include end: succ_card_six_ge_seven_recip_sum_le

theorem deficiency_stratum_succ_card_six_cardM_le_six (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M)
    (hN : 2 ≤ N) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hexcess : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) (hcardM : M.primeFactors.card ≤ 6)
    (hcardN : N.primeFactors.card = 6) (h7 : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    (∑ q ∈ N.primeFactors, N / q) < M := by
  set a : ℚ := 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 with ha
  set b : ℚ := 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 with hb
  have hMq : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hNq : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hSM : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hSN : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N := inv_sum_eq_div N hN hsqN
  have hA : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) ≤ a := by
    have hinf : (Set.ofPred (fun x : ℕ => Nat.Prime x)).Infinite := Nat.infinite_setOf_prime
    have hpos : ∀ x, (Nat.Prime x) → 0 < x := fun x hx => hx.pos
    have h := env_nth_seven (fun x : ℕ => Nat.Prime x) hinf hpos M.primeFactors.card
      M.primeFactors rfl (fun p hp => Nat.prime_of_mem_primeFactors hp)
    refine le_trans h ?_
    have hsub : Finset.range M.primeFactors.card ⊆ Finset.range 6 := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    have hmono : ∑ i ∈ Finset.range M.primeFactors.card, ((Nat.nth (fun x : ℕ => Nat.Prime x) i : ℕ) : ℚ)⁻¹
        ≤ ∑ i ∈ Finset.range 6, ((Nat.nth (fun x : ℕ => Nat.Prime x) i : ℕ) : ℚ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    refine le_trans hmono ?_
    have key : ∀ (i m : ℕ), Nat.Prime m → Nat.count (fun x : ℕ => Nat.Prime x) m = i →
        Nat.nth (fun x : ℕ => Nat.Prime x) i = m := by
      intro i m hm hc
      rw [← hc]
      exact Nat.nth_count hm
    have n0 : Nat.nth (fun x : ℕ => Nat.Prime x) 0 = 2 := key 0 2 (by decide) (by decide)
    have n1 : Nat.nth (fun x : ℕ => Nat.Prime x) 1 = 3 := key 1 3 (by decide) (by decide)
    have n2 : Nat.nth (fun x : ℕ => Nat.Prime x) 2 = 5 := key 2 5 (by decide) (by decide)
    have n3 : Nat.nth (fun x : ℕ => Nat.Prime x) 3 = 7 := key 3 7 (by decide) (by decide)
    have n4 : Nat.nth (fun x : ℕ => Nat.Prime x) 4 = 11 := key 4 11 (by decide) (by decide)
    have n5 : Nat.nth (fun x : ℕ => Nat.Prime x) 5 = 13 := key 5 13 (by decide) (by decide)
    rw [ha]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, n0, n1, n2, n3, n4, n5, Nat.cast_ofNat]
    norm_num
  have hNle : (N : ℚ) ≤ a * M := by
    have h : (N : ℚ) / M ≤ a := by
      rw [← hSM]
      exact hA
    have h2 : ((N : ℚ) / M) * M ≤ a * M := mul_le_mul_of_nonneg_right h hMq.le
    rwa [div_mul_cancel₀ _ hMq.ne'] at h2
  have hDNle : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) ≤ b * N := by
    have h : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N ≤ b := by
      rw [← hSN, hb]
      exact succ_card_six_ge_seven_recip_sum_le N hN hsqN hcardN h7
    have h2 : (((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N) * N ≤ b * N :=
      mul_le_mul_of_nonneg_right h hNq.le
    rwa [div_mul_cancel₀ _ hNq.ne'] at h2
  have hbpos : (0 : ℚ) < b := by rw [hb]; norm_num
  have hprod : a * b < 1 := by
    rw [ha, hb]
    exact card_six_envelope_product_lt_one
  have h3 : b * (a * M) < M := by
    have hmul : (a * b) * M < 1 * M := mul_lt_mul_of_pos_right hprod hMq
    rw [one_mul] at hmul
    have hrw : b * (a * M) = (a * b) * M := by ring
    rw [hrw]
    exact hmul
  have h2 : b * N ≤ b * (a * M) := mul_le_mul_of_nonneg_left hNle hbpos.le
  have hlt : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) < M :=
    lt_of_le_of_lt (le_trans hDNle h2) h3
  exact_mod_cast hlt
-- simp.AI include end: deficiency_stratum_succ_card_six_cardM_le_six

-- simp.AI include begin: deficiency_stratum_succ_card_seven_cardM_le_six sha256=2429ef8800d0024ea9afe87e1ce29f4ea26c37fe0f805aee5a06b0921f89944c
-- card-7 stratum with card(M) <= 6

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem deficiency_stratum_succ_card_seven_cardM_le_six (M N : ℕ) (hM : 2 ≤ M)
    (hsqM : Squarefree M) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hexcess : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) (hcardM : M.primeFactors.card ≤ 6)
    (hcardN : N.primeFactors.card = 7) (h7 : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    (∑ q ∈ N.primeFactors, N / q) < M := by
  set a : ℚ := 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 with ha
  set b : ℚ := 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 + 1 / 29 with hb
  have hMq : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hNq : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hSM : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hSN : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N := inv_sum_eq_div N hN hsqN
  have hA : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) ≤ a := by
    have hinf : (Set.ofPred (fun x : ℕ => Nat.Prime x)).Infinite := Nat.infinite_setOf_prime
    have hpos : ∀ x, (Nat.Prime x) → 0 < x := fun x hx => hx.pos
    have h := env_nth_seven (fun x : ℕ => Nat.Prime x) hinf hpos M.primeFactors.card
      M.primeFactors rfl (fun p hp => Nat.prime_of_mem_primeFactors hp)
    refine le_trans h ?_
    have hsub : Finset.range M.primeFactors.card ⊆ Finset.range 6 := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    have hmono : ∑ i ∈ Finset.range M.primeFactors.card,
          ((Nat.nth (fun x : ℕ => Nat.Prime x) i : ℕ) : ℚ)⁻¹
        ≤ ∑ i ∈ Finset.range 6, ((Nat.nth (fun x : ℕ => Nat.Prime x) i : ℕ) : ℚ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    refine le_trans hmono ?_
    have key : ∀ (i m : ℕ), Nat.Prime m → Nat.count (fun x : ℕ => Nat.Prime x) m = i →
        Nat.nth (fun x : ℕ => Nat.Prime x) i = m := by
      intro i m hm hc
      rw [← hc]
      exact Nat.nth_count hm
    have n0 : Nat.nth (fun x : ℕ => Nat.Prime x) 0 = 2 := key 0 2 (by decide) (by decide)
    have n1 : Nat.nth (fun x : ℕ => Nat.Prime x) 1 = 3 := key 1 3 (by decide) (by decide)
    have n2 : Nat.nth (fun x : ℕ => Nat.Prime x) 2 = 5 := key 2 5 (by decide) (by decide)
    have n3 : Nat.nth (fun x : ℕ => Nat.Prime x) 3 = 7 := key 3 7 (by decide) (by decide)
    have n4 : Nat.nth (fun x : ℕ => Nat.Prime x) 4 = 11 := key 4 11 (by decide) (by decide)
    have n5 : Nat.nth (fun x : ℕ => Nat.Prime x) 5 = 13 := key 5 13 (by decide) (by decide)
    rw [ha]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, n0, n1, n2, n3, n4, n5,
      Nat.cast_ofNat]
    norm_num
  have hB : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) ≤ b := by
    have hinf : (Set.ofPred (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x)).Infinite := by
      have h1 : ({x : ℕ | Nat.Prime x} \ {x : ℕ | x < 7}).Infinite :=
        Nat.infinite_setOf_prime.diff (Set.finite_lt_nat 7)
      refine Set.Infinite.mono ?_ h1
      intro x hx
      simp only [Set.mem_setOf_eq, Set.mem_diff] at hx ⊢
      exact ⟨hx.1, by omega⟩
    have hpos : ∀ x, (Nat.Prime x ∧ 7 ≤ x) → 0 < x := by
      intro x hx; have := hx.1.two_le; omega
    have h := env_nth_seven (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) hinf hpos N.primeFactors.card
      N.primeFactors rfl (fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, h7 q hq⟩)
    refine le_trans h ?_
    rw [hcardN]
    have key : ∀ (i m : ℕ), (Nat.Prime m ∧ 7 ≤ m) →
        Nat.count (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) m = i →
        Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) i = m := by
      intro i m hm hc
      rw [← hc]
      exact Nat.nth_count hm
    have n0 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 0 = 7 := key 0 7 (by decide) (by decide)
    have n1 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 1 = 11 :=
      key 1 11 (by decide) (by decide)
    have n2 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 2 = 13 :=
      key 2 13 (by decide) (by decide)
    have n3 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 3 = 17 :=
      key 3 17 (by decide) (by decide)
    have n4 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 4 = 19 :=
      key 4 19 (by decide) (by decide)
    have n5 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 5 = 23 :=
      key 5 23 (by decide) (by decide)
    have n6 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 6 = 29 :=
      key 6 29 (by decide) (by decide)
    rw [hb]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, n0, n1, n2, n3, n4, n5, n6,
      Nat.cast_ofNat]
    norm_num
  have hNle : (N : ℚ) ≤ a * M := by
    have h : (N : ℚ) / M ≤ a := by
      rw [← hSM]
      exact hA
    have h2 : ((N : ℚ) / M) * M ≤ a * M := mul_le_mul_of_nonneg_right h hMq.le
    rwa [div_mul_cancel₀ _ hMq.ne'] at h2
  have hDNle : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) ≤ b * N := by
    have h : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N ≤ b := by
      rw [← hSN]
      exact hB
    have h2 : (((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N) * N ≤ b * N :=
      mul_le_mul_of_nonneg_right h hNq.le
    rwa [div_mul_cancel₀ _ hNq.ne'] at h2
  have hbpos : (0 : ℚ) < b := by rw [hb]; norm_num
  have hprod : a * b < 1 := by
    rw [ha, hb]
    norm_num
  have h3 : b * (a * M) < M := by
    have hmul : (a * b) * M < 1 * M := mul_lt_mul_of_pos_right hprod hMq
    rw [one_mul] at hmul
    have hrw : b * (a * M) = (a * b) * M := by ring
    rw [hrw]
    exact hmul
  have h2 : b * N ≤ b * (a * M) := mul_le_mul_of_nonneg_left hNle hbpos.le
  have hlt : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) < M :=
    lt_of_le_of_lt (le_trans hDNle h2) h3
  exact_mod_cast hlt
-- simp.AI include end: deficiency_stratum_succ_card_seven_cardM_le_six

-- simp.AI include begin: deficiency_stratum_succ_card_eight_cardM_le_sixteen sha256=028e31664f754b7e713277be8011e815cdbf1b12f8d67661bdedbc8ec8e4ac01
-- omega(N) = 8 stratum, card(M) <= 16

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem deficiency_stratum_succ_card_eight_cardM_le_sixteen (M N : ℕ) (hM : 2 ≤ M)
    (hsqM : Squarefree M) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hexcess : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) (hcardM : M.primeFactors.card ≤ 16)
    (hcardN : N.primeFactors.card = 8) (h7 : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    (∑ q ∈ N.primeFactors, N / q) < M := by
  set a : ℚ := 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23
    + 1 / 29 + 1 / 31 + 1 / 37 + 1 / 41 + 1 / 43 + 1 / 47 + 1 / 53 with ha
  set b : ℚ := 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 + 1 / 29 + 1 / 31 with hb
  have hMq : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hNq : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hSM : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hSN : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N := inv_sum_eq_div N hN hsqN
  have hA : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) ≤ a := by
    have hinf : (Set.ofPred (fun x : ℕ => Nat.Prime x)).Infinite := Nat.infinite_setOf_prime
    have hpos : ∀ x, (Nat.Prime x) → 0 < x := fun x hx => hx.pos
    have h := sum_inv_le_nth (fun x : ℕ => Nat.Prime x) hinf hpos M.primeFactors.card
      M.primeFactors rfl (fun p hp => Nat.prime_of_mem_primeFactors hp)
    refine le_trans h ?_
    have hsub : Finset.range M.primeFactors.card ⊆ Finset.range 16 := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    have hmono : ∑ i ∈ Finset.range M.primeFactors.card,
          ((Nat.nth (fun x : ℕ => Nat.Prime x) i : ℕ) : ℚ)⁻¹
        ≤ ∑ i ∈ Finset.range 16, ((Nat.nth (fun x : ℕ => Nat.Prime x) i : ℕ) : ℚ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    refine le_trans hmono ?_
    have key : ∀ (i m : ℕ), Nat.Prime m → Nat.count (fun x : ℕ => Nat.Prime x) m = i →
        Nat.nth (fun x : ℕ => Nat.Prime x) i = m := by
      intro i m hm hc
      rw [← hc]
      exact Nat.nth_count hm
    have n0 : Nat.nth (fun x : ℕ => Nat.Prime x) 0 = 2 := key 0 2 (by decide) (by decide)
    have n1 : Nat.nth (fun x : ℕ => Nat.Prime x) 1 = 3 := key 1 3 (by decide) (by decide)
    have n2 : Nat.nth (fun x : ℕ => Nat.Prime x) 2 = 5 := key 2 5 (by decide) (by decide)
    have n3 : Nat.nth (fun x : ℕ => Nat.Prime x) 3 = 7 := key 3 7 (by decide) (by decide)
    have n4 : Nat.nth (fun x : ℕ => Nat.Prime x) 4 = 11 := key 4 11 (by decide) (by decide)
    have n5 : Nat.nth (fun x : ℕ => Nat.Prime x) 5 = 13 := key 5 13 (by decide) (by decide)
    have n6 : Nat.nth (fun x : ℕ => Nat.Prime x) 6 = 17 := key 6 17 (by decide) (by decide)
    have n7 : Nat.nth (fun x : ℕ => Nat.Prime x) 7 = 19 := key 7 19 (by decide) (by decide)
    have n8 : Nat.nth (fun x : ℕ => Nat.Prime x) 8 = 23 := key 8 23 (by decide) (by decide)
    have n9 : Nat.nth (fun x : ℕ => Nat.Prime x) 9 = 29 := key 9 29 (by decide) (by decide)
    have n10 : Nat.nth (fun x : ℕ => Nat.Prime x) 10 = 31 := key 10 31 (by decide) (by decide)
    have n11 : Nat.nth (fun x : ℕ => Nat.Prime x) 11 = 37 := key 11 37 (by decide) (by decide)
    have n12 : Nat.nth (fun x : ℕ => Nat.Prime x) 12 = 41 := key 12 41 (by decide) (by decide)
    have n13 : Nat.nth (fun x : ℕ => Nat.Prime x) 13 = 43 := key 13 43 (by decide) (by decide)
    have n14 : Nat.nth (fun x : ℕ => Nat.Prime x) 14 = 47 := key 14 47 (by decide) (by decide)
    have n15 : Nat.nth (fun x : ℕ => Nat.Prime x) 15 = 53 := key 15 53 (by decide) (by decide)
    rw [ha]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, n0, n1, n2, n3, n4, n5, n6, n7,
      n8, n9, n10, n11, n12, n13, n14, n15, Nat.cast_ofNat]
    norm_num
  have hB : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) ≤ b := by
    have hinf : (Set.ofPred (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x)).Infinite := by
      have h1 : ({x : ℕ | Nat.Prime x} \ {x : ℕ | x < 7}).Infinite :=
        Nat.infinite_setOf_prime.diff (Set.finite_lt_nat 7)
      refine Set.Infinite.mono ?_ h1
      intro x hx
      simp only [Set.mem_setOf_eq, Set.mem_diff] at hx ⊢
      exact ⟨hx.1, by omega⟩
    have hpos : ∀ x, (Nat.Prime x ∧ 7 ≤ x) → 0 < x := by
      intro x hx; have := hx.1.two_le; omega
    have h := sum_inv_le_nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) hinf hpos N.primeFactors.card
      N.primeFactors rfl (fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, h7 q hq⟩)
    refine le_trans h ?_
    rw [hcardN]
    have key : ∀ (i m : ℕ), (Nat.Prime m ∧ 7 ≤ m) →
        Nat.count (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) m = i →
        Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) i = m := by
      intro i m hm hc
      rw [← hc]
      exact Nat.nth_count hm
    have n0 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 0 = 7 :=
      key 0 7 (by decide) (by decide)
    have n1 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 1 = 11 :=
      key 1 11 (by decide) (by decide)
    have n2 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 2 = 13 :=
      key 2 13 (by decide) (by decide)
    have n3 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 3 = 17 :=
      key 3 17 (by decide) (by decide)
    have n4 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 4 = 19 :=
      key 4 19 (by decide) (by decide)
    have n5 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 5 = 23 :=
      key 5 23 (by decide) (by decide)
    have n6 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 6 = 29 :=
      key 6 29 (by decide) (by decide)
    have n7 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 7 = 31 :=
      key 7 31 (by decide) (by decide)
    rw [hb]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, n0, n1, n2, n3, n4, n5, n6, n7,
      Nat.cast_ofNat]
    norm_num
  have hNle : (N : ℚ) ≤ a * M := by
    have h : (N : ℚ) / M ≤ a := by
      rw [← hSM]
      exact hA
    have h2 : ((N : ℚ) / M) * M ≤ a * M := mul_le_mul_of_nonneg_right h hMq.le
    rwa [div_mul_cancel₀ _ hMq.ne'] at h2
  have hDNle : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) ≤ b * N := by
    have h : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N ≤ b := by
      rw [← hSN]
      exact hB
    have h2 : (((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N) * N ≤ b * N :=
      mul_le_mul_of_nonneg_right h hNq.le
    rwa [div_mul_cancel₀ _ hNq.ne'] at h2
  have hbpos : (0 : ℚ) < b := by rw [hb]; norm_num
  have hprod : a * b < 1 := by
    rw [ha, hb]
    norm_num
  have h3 : b * (a * M) < M := by
    have hmul : (a * b) * M < 1 * M := mul_lt_mul_of_pos_right hprod hMq
    rw [one_mul] at hmul
    have hrw : b * (a * M) = (a * b) * M := by ring
    rw [hrw]
    exact hmul
  have h2 : b * N ≤ b * (a * M) := mul_le_mul_of_nonneg_left hNle hbpos.le
  have hlt : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) < M :=
    lt_of_le_of_lt (le_trans hDNle h2) h3
  exact_mod_cast hlt
-- simp.AI include end: deficiency_stratum_succ_card_eight_cardM_le_sixteen

-- simp.AI include begin: deficiency_stratum_succ_card_nine_cardM_le_twelve sha256=a93762c2aacf1bb4aee635c243bb897bf348fceb1d5192c016064b1bfdae814e
-- omega(N) = 9 stratum, card(M) <= 12

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem deficiency_stratum_succ_card_nine_cardM_le_twelve (M N : ℕ) (hM : 2 ≤ M)
    (hsqM : Squarefree M) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hexcess : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) (hcardM : M.primeFactors.card ≤ 12)
    (hcardN : N.primeFactors.card = 9) (h7 : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    (∑ q ∈ N.primeFactors, N / q) < M := by
  set a : ℚ := 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23
    + 1 / 29 + 1 / 31 + 1 / 37 with ha
  set b : ℚ := 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 + 1 / 29 + 1 / 31 + 1 / 37 with hb
  have hMq : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hNq : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hSM : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hSN : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N := inv_sum_eq_div N hN hsqN
  have hA : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) ≤ a := by
    have hinf : (Set.ofPred (fun x : ℕ => Nat.Prime x)).Infinite := Nat.infinite_setOf_prime
    have hpos : ∀ x, (Nat.Prime x) → 0 < x := fun x hx => hx.pos
    have h := sum_inv_le_nth (fun x : ℕ => Nat.Prime x) hinf hpos M.primeFactors.card
      M.primeFactors rfl (fun p hp => Nat.prime_of_mem_primeFactors hp)
    refine le_trans h ?_
    have hsub : Finset.range M.primeFactors.card ⊆ Finset.range 12 := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    have hmono : ∑ i ∈ Finset.range M.primeFactors.card,
          ((Nat.nth (fun x : ℕ => Nat.Prime x) i : ℕ) : ℚ)⁻¹
        ≤ ∑ i ∈ Finset.range 12, ((Nat.nth (fun x : ℕ => Nat.Prime x) i : ℕ) : ℚ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    refine le_trans hmono ?_
    have key : ∀ (i m : ℕ), Nat.Prime m → Nat.count (fun x : ℕ => Nat.Prime x) m = i →
        Nat.nth (fun x : ℕ => Nat.Prime x) i = m := by
      intro i m hm hc
      rw [← hc]
      exact Nat.nth_count hm
    have n0 : Nat.nth (fun x : ℕ => Nat.Prime x) 0 = 2 := key 0 2 (by decide) (by decide)
    have n1 : Nat.nth (fun x : ℕ => Nat.Prime x) 1 = 3 := key 1 3 (by decide) (by decide)
    have n2 : Nat.nth (fun x : ℕ => Nat.Prime x) 2 = 5 := key 2 5 (by decide) (by decide)
    have n3 : Nat.nth (fun x : ℕ => Nat.Prime x) 3 = 7 := key 3 7 (by decide) (by decide)
    have n4 : Nat.nth (fun x : ℕ => Nat.Prime x) 4 = 11 := key 4 11 (by decide) (by decide)
    have n5 : Nat.nth (fun x : ℕ => Nat.Prime x) 5 = 13 := key 5 13 (by decide) (by decide)
    have n6 : Nat.nth (fun x : ℕ => Nat.Prime x) 6 = 17 := key 6 17 (by decide) (by decide)
    have n7 : Nat.nth (fun x : ℕ => Nat.Prime x) 7 = 19 := key 7 19 (by decide) (by decide)
    have n8 : Nat.nth (fun x : ℕ => Nat.Prime x) 8 = 23 := key 8 23 (by decide) (by decide)
    have n9 : Nat.nth (fun x : ℕ => Nat.Prime x) 9 = 29 := key 9 29 (by decide) (by decide)
    have n10 : Nat.nth (fun x : ℕ => Nat.Prime x) 10 = 31 := key 10 31 (by decide) (by decide)
    have n11 : Nat.nth (fun x : ℕ => Nat.Prime x) 11 = 37 := key 11 37 (by decide) (by decide)
    rw [ha]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, n0, n1, n2, n3, n4, n5, n6, n7,
      n8, n9, n10, n11, Nat.cast_ofNat]
    norm_num
  have hB : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) ≤ b := by
    have hinf : (Set.ofPred (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x)).Infinite := by
      have h1 : ({x : ℕ | Nat.Prime x} \ {x : ℕ | x < 7}).Infinite :=
        Nat.infinite_setOf_prime.diff (Set.finite_lt_nat 7)
      refine Set.Infinite.mono ?_ h1
      intro x hx
      simp only [Set.mem_setOf_eq, Set.mem_diff] at hx ⊢
      exact ⟨hx.1, by omega⟩
    have hpos : ∀ x, (Nat.Prime x ∧ 7 ≤ x) → 0 < x := by
      intro x hx; have := hx.1.two_le; omega
    have h := sum_inv_le_nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) hinf hpos N.primeFactors.card
      N.primeFactors rfl (fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, h7 q hq⟩)
    refine le_trans h ?_
    rw [hcardN]
    have key : ∀ (i m : ℕ), (Nat.Prime m ∧ 7 ≤ m) →
        Nat.count (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) m = i →
        Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) i = m := by
      intro i m hm hc
      rw [← hc]
      exact Nat.nth_count hm
    have m0 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 0 = 7 :=
      key 0 7 (by decide) (by decide)
    have m1 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 1 = 11 :=
      key 1 11 (by decide) (by decide)
    have m2 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 2 = 13 :=
      key 2 13 (by decide) (by decide)
    have m3 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 3 = 17 :=
      key 3 17 (by decide) (by decide)
    have m4 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 4 = 19 :=
      key 4 19 (by decide) (by decide)
    have m5 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 5 = 23 :=
      key 5 23 (by decide) (by decide)
    have m6 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 6 = 29 :=
      key 6 29 (by decide) (by decide)
    have m7 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 7 = 31 :=
      key 7 31 (by decide) (by decide)
    have m8 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 8 = 37 :=
      key 8 37 (by decide) (by decide)
    rw [hb]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6, m7,
      m8, Nat.cast_ofNat]
    norm_num
  have hNle : (N : ℚ) ≤ a * M := by
    have h : (N : ℚ) / M ≤ a := by
      rw [← hSM]
      exact hA
    have h2 : ((N : ℚ) / M) * M ≤ a * M := mul_le_mul_of_nonneg_right h hMq.le
    rwa [div_mul_cancel₀ _ hMq.ne'] at h2
  have hDNle : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) ≤ b * N := by
    have h : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N ≤ b := by
      rw [← hSN]
      exact hB
    have h2 : (((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N) * N ≤ b * N :=
      mul_le_mul_of_nonneg_right h hNq.le
    rwa [div_mul_cancel₀ _ hNq.ne'] at h2
  have hbpos : (0 : ℚ) < b := by rw [hb]; norm_num
  have hprod : a * b < 1 := by
    rw [ha, hb]
    norm_num
  have h3 : b * (a * M) < M := by
    have hmul : (a * b) * M < 1 * M := mul_lt_mul_of_pos_right hprod hMq
    rw [one_mul] at hmul
    have hrw : b * (a * M) = (a * b) * M := by ring
    rw [hrw]
    exact hmul
  have h2 : b * N ≤ b * (a * M) := mul_le_mul_of_nonneg_left hNle hbpos.le
  have hlt : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) < M :=
    lt_of_le_of_lt (le_trans hDNle h2) h3
  exact_mod_cast hlt
-- simp.AI include end: deficiency_stratum_succ_card_nine_cardM_le_twelve

-- simp.AI include begin: deficiency_stratum_succ_card_le_ten_cardM_le_ten sha256=6626851d7be86d148cf5b9a055571c47f22f3ae479a5939cc7935e852a748fe7
-- rectangle: card(M) <= 10, card(N) <= 10, N 7-free

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem deficiency_stratum_succ_card_le_ten_cardM_le_ten (M N : ℕ) (hM : 2 ≤ M)
    (hsqM : Squarefree M) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hexcess : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) (hcardM : M.primeFactors.card ≤ 10)
    (hcardN : N.primeFactors.card ≤ 10) (h7 : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    (∑ q ∈ N.primeFactors, N / q) < M := by
  set a : ℚ := 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23
    + 1 / 29 with ha
  set b : ℚ := 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 + 1 / 29 + 1 / 31 + 1 / 37
    + 1 / 41 with hb
  have hMq : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hNq : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hSM : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hSN : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N := inv_sum_eq_div N hN hsqN
  have hA : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) ≤ a := by
    have hinf : (Set.ofPred (fun x : ℕ => Nat.Prime x)).Infinite := Nat.infinite_setOf_prime
    have hpos : ∀ x, (Nat.Prime x) → 0 < x := fun x hx => hx.pos
    have h := sum_inv_le_nth (fun x : ℕ => Nat.Prime x) hinf hpos M.primeFactors.card
      M.primeFactors rfl (fun p hp => Nat.prime_of_mem_primeFactors hp)
    refine le_trans h ?_
    have hsub : Finset.range M.primeFactors.card ⊆ Finset.range 10 := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    have hmono : ∑ i ∈ Finset.range M.primeFactors.card,
          ((Nat.nth (fun x : ℕ => Nat.Prime x) i : ℕ) : ℚ)⁻¹
        ≤ ∑ i ∈ Finset.range 10, ((Nat.nth (fun x : ℕ => Nat.Prime x) i : ℕ) : ℚ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    refine le_trans hmono ?_
    have key : ∀ (i m : ℕ), Nat.Prime m → Nat.count (fun x : ℕ => Nat.Prime x) m = i →
        Nat.nth (fun x : ℕ => Nat.Prime x) i = m := by
      intro i m hm hc
      rw [← hc]
      exact Nat.nth_count hm
    have n0 : Nat.nth (fun x : ℕ => Nat.Prime x) 0 = 2 := key 0 2 (by decide) (by decide)
    have n1 : Nat.nth (fun x : ℕ => Nat.Prime x) 1 = 3 := key 1 3 (by decide) (by decide)
    have n2 : Nat.nth (fun x : ℕ => Nat.Prime x) 2 = 5 := key 2 5 (by decide) (by decide)
    have n3 : Nat.nth (fun x : ℕ => Nat.Prime x) 3 = 7 := key 3 7 (by decide) (by decide)
    have n4 : Nat.nth (fun x : ℕ => Nat.Prime x) 4 = 11 := key 4 11 (by decide) (by decide)
    have n5 : Nat.nth (fun x : ℕ => Nat.Prime x) 5 = 13 := key 5 13 (by decide) (by decide)
    have n6 : Nat.nth (fun x : ℕ => Nat.Prime x) 6 = 17 := key 6 17 (by decide) (by decide)
    have n7 : Nat.nth (fun x : ℕ => Nat.Prime x) 7 = 19 := key 7 19 (by decide) (by decide)
    have n8 : Nat.nth (fun x : ℕ => Nat.Prime x) 8 = 23 := key 8 23 (by decide) (by decide)
    have n9 : Nat.nth (fun x : ℕ => Nat.Prime x) 9 = 29 := key 9 29 (by decide) (by decide)
    rw [ha]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, n0, n1, n2, n3, n4, n5, n6, n7,
      n8, n9, Nat.cast_ofNat]
    norm_num
  have hB : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) ≤ b := by
    have hinf : (Set.ofPred (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x)).Infinite := by
      have h1 : ({x : ℕ | Nat.Prime x} \ {x : ℕ | x < 7}).Infinite :=
        Nat.infinite_setOf_prime.diff (Set.finite_lt_nat 7)
      refine Set.Infinite.mono ?_ h1
      intro x hx
      simp only [Set.mem_setOf_eq, Set.mem_diff] at hx ⊢
      exact ⟨hx.1, by omega⟩
    have hpos : ∀ x, (Nat.Prime x ∧ 7 ≤ x) → 0 < x := by
      intro x hx; have := hx.1.two_le; omega
    have h := sum_inv_le_nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) hinf hpos N.primeFactors.card
      N.primeFactors rfl (fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, h7 q hq⟩)
    refine le_trans h ?_
    have hsub : Finset.range N.primeFactors.card ⊆ Finset.range 10 := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    have hmono : ∑ i ∈ Finset.range N.primeFactors.card,
          ((Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) i : ℕ) : ℚ)⁻¹
        ≤ ∑ i ∈ Finset.range 10, ((Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) i : ℕ) : ℚ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    refine le_trans hmono ?_
    have key : ∀ (i m : ℕ), (Nat.Prime m ∧ 7 ≤ m) →
        Nat.count (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) m = i →
        Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) i = m := by
      intro i m hm hc
      rw [← hc]
      exact Nat.nth_count hm
    have m0 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 0 = 7 :=
      key 0 7 (by decide) (by decide)
    have m1 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 1 = 11 :=
      key 1 11 (by decide) (by decide)
    have m2 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 2 = 13 :=
      key 2 13 (by decide) (by decide)
    have m3 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 3 = 17 :=
      key 3 17 (by decide) (by decide)
    have m4 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 4 = 19 :=
      key 4 19 (by decide) (by decide)
    have m5 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 5 = 23 :=
      key 5 23 (by decide) (by decide)
    have m6 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 6 = 29 :=
      key 6 29 (by decide) (by decide)
    have m7 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 7 = 31 :=
      key 7 31 (by decide) (by decide)
    have m8 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 8 = 37 :=
      key 8 37 (by decide) (by decide)
    have m9 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 9 = 41 :=
      key 9 41 (by decide) (by decide)
    rw [hb]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6, m7,
      m8, m9, Nat.cast_ofNat]
    norm_num
  have hNle : (N : ℚ) ≤ a * M := by
    have h : (N : ℚ) / M ≤ a := by
      rw [← hSM]
      exact hA
    have h2 : ((N : ℚ) / M) * M ≤ a * M := mul_le_mul_of_nonneg_right h hMq.le
    rwa [div_mul_cancel₀ _ hMq.ne'] at h2
  have hDNle : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) ≤ b * N := by
    have h : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N ≤ b := by
      rw [← hSN]
      exact hB
    have h2 : (((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N) * N ≤ b * N :=
      mul_le_mul_of_nonneg_right h hNq.le
    rwa [div_mul_cancel₀ _ hNq.ne'] at h2
  have hbpos : (0 : ℚ) < b := by rw [hb]; norm_num
  have hprod : a * b < 1 := by
    rw [ha, hb]
    norm_num
  have h3 : b * (a * M) < M := by
    have hmul : (a * b) * M < 1 * M := mul_lt_mul_of_pos_right hprod hMq
    rw [one_mul] at hmul
    have hrw : b * (a * M) = (a * b) * M := by ring
    rw [hrw]
    exact hmul
  have h2 : b * N ≤ b * (a * M) := mul_le_mul_of_nonneg_left hNle hbpos.le
  have hlt : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) < M :=
    lt_of_le_of_lt (le_trans hDNle h2) h3
  exact_mod_cast hlt
-- simp.AI include end: deficiency_stratum_succ_card_le_ten_cardM_le_ten
theorem deficiency_stratum_succ_card_le_ten_sevenfree (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hexcess : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
    (hcardN : N.primeFactors.card ≤ 10) (hcardN5 : 5 ≤ N.primeFactors.card)
    (hmin : ∀ q ∈ N.primeFactors, 7 ≤ q) (hcardM : M.primeFactors.card ≤ 6) :
    (∑ q ∈ N.primeFactors, N / q) < M := by
  have hc : N.primeFactors.card = 5 ∨ N.primeFactors.card = 6 ∨ N.primeFactors.card = 7 ∨
      N.primeFactors.card = 8 ∨ N.primeFactors.card = 9 ∨ N.primeFactors.card = 10 := by omega
  rcases hc with h | h | h | h | h | h
  · exact deficiency_stratum_succ_card_five_sevenfree M N hM hN hsqM hsqN hMN hexcess h hmin hcardM
  · exact deficiency_stratum_succ_card_six_cardM_le_six M N hM hsqM hN hsqN hMN hexcess hcardM h hmin
  · exact deficiency_stratum_succ_card_seven_cardM_le_six M N hM hsqM hN hsqN hMN hexcess hcardM h hmin
  · exact deficiency_stratum_succ_card_eight_cardM_le_sixteen M N hM hsqM hN hsqN hMN hexcess
      (by omega) h hmin
  · exact deficiency_stratum_succ_card_nine_cardM_le_twelve M N hM hsqM hN hsqN hMN hexcess
      (by omega) h hmin
  · exact deficiency_stratum_succ_card_le_ten_cardM_le_ten M N hM hsqM hN hsqN hMN hexcess
      (by omega) (by omega) hmin
