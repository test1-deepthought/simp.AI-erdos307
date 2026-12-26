import Mathlib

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
