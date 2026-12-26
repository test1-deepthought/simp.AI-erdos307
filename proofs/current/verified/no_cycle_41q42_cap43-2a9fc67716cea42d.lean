import Mathlib

-- simp.AI include begin: cycle_41q42_card_ge_fifteen_of_five_mem sha256=60fa67bc9573d23022f8189f1638dc77c8348f34f9914de34ca8543a4e37794c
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

theorem sum_inv_le_of_card_le_thirteen_seven (T : Finset ℕ)
    (hT : ∀ q ∈ T, Nat.Prime q ∧ 7 ≤ q) (hcard : T.card ≤ 13) :
    ∑ q ∈ T, (q : ℚ)⁻¹ < 4 / 5 := by
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max a 7 + 1)
    refine ⟨p, ⟨hpp, by omega⟩, by omega⟩
  have hpos : ∀ x, (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) x → 0 < x := fun x hx => hx.1.pos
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
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 12 = 53) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact nth_of_count _ _ _ (by norm_num) (by decide)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hv
  have hle13 : ∑ i ∈ Finset.range T.card, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 13, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hcard)
      (fun i _ _ => by positivity)
  have hsum : ∑ i ∈ Finset.range 13,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹ < 4 / 5 := by
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    norm_num
  linarith

theorem cycle_41q42_card_ge_fifteen_of_five_mem (M N q : ℕ) (hq : Nat.Prime q) (hq43 : 43 ≤ q)
    (hM : M = 42 * q) (hN : N = 41 * q + 42) (hN2 : 2 ≤ N) (hsqN : Squarefree N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (h5 : ∀ r ∈ N.primeFactors, 5 ≤ r)
    (hfive : 5 ∈ N.primeFactors) : 15 ≤ N.primeFactors.card := by
  by_contra hc
  have hcard : N.primeFactors.card ≤ 14 := by omega
  have hS : (∑ r ∈ N.primeFactors, (r : ℚ)⁻¹) = (M : ℚ) / N := by
    rw [inv_sum_eq_div N hN2 hsqN, hNM]
  have hsplit : (∑ r ∈ N.primeFactors, (r : ℚ)⁻¹)
      = ((5 : ℕ) : ℚ)⁻¹ + ∑ r ∈ N.primeFactors.erase 5, (r : ℚ)⁻¹ := by
    rw [← Finset.add_sum_erase N.primeFactors (fun r : ℕ => (r : ℚ)⁻¹) hfive]
  have hTcard : (N.primeFactors.erase 5).card ≤ 13 := by
    rw [Finset.card_erase_of_mem hfive]; omega
  have hT7 : ∀ r ∈ N.primeFactors.erase 5, Nat.Prime r ∧ 7 ≤ r := by
    intro r hr
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hr
    have hpr : Nat.Prime r := (Nat.mem_primeFactors.mp hmem).1
    have hge : 5 ≤ r := h5 r hmem
    refine ⟨hpr, ?_⟩
    have h2 := hpr.two_le
    have hr6 : r ≠ 6 := by
      intro h
      rw [h] at hpr
      exact absurd hpr (by decide)
    omega
  have hupper := sum_inv_le_of_card_le_thirteen_seven (N.primeFactors.erase 5) hT7 hTcard
  have hlow : (1 : ℚ) < (M : ℚ) / N := by
    have hMNlt : N < M := by omega
    have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
    rw [lt_div_iff₀ hNpos, one_mul]
    exact_mod_cast hMNlt
  have h151 : ((5 : ℕ) : ℚ)⁻¹ = 1 / 5 := by norm_num
  rw [h151] at hsplit
  linarith
-- simp.AI include end: cycle_41q42_card_ge_fifteen_of_five_mem

-- simp.AI include begin: cycle_41q42_q_ge_of_no_five sha256=1d70dfe5be5390183c0f3405235d102a60bdbf817b85b64f817e651bc574b1de
-- simp.AI include begin: cycle_41q42_card_ge_sixteen sha256=f9d719d84a501c4d68af5307b9ac86e61e733223e44ed251abbd0c9762ecfbb0
-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem cycle_41q42_card_ge_sixteen (M N q : ℕ) (hq : Nat.Prime q) (hq11 : 11 ≤ q)
    (hM : M = 42 * q) (hN : N = 41 * q + 42) (hN2 : 2 ≤ N) (hsqN : Squarefree N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M)
    (h7 : ∀ r ∈ N.primeFactors, 7 ≤ r) :
    16 ≤ N.primeFactors.card := by
  by_contra hc
  have hcard : N.primeFactors.card ≤ 15 := by omega
  have hS : (∑ r ∈ N.primeFactors, (r : ℚ)⁻¹) = (M : ℚ) / N := by
    rw [inv_sum_eq_div N hN2 hsqN, hNM]
  have hupper : (∑ r ∈ N.primeFactors, (r : ℚ)⁻¹) < 210 / 247 :=
    sum_inv_le_of_card_le_fifteen_seven N.primeFactors
      (fun r hr => ⟨(Nat.mem_primeFactors.mp hr).1, h7 r hr⟩) hcard
  have hlow : (210 : ℚ) / 247 ≤ (M : ℚ) / N := by
    rw [hM, hN]
    push_cast
    have hq' : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (by omega : 5 ≤ q)
    have hpos : (0 : ℚ) < (41 : ℚ) * (q : ℚ) + 42 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith
-- simp.AI include end: cycle_41q42_card_ge_sixteen

-- simp.AI include begin: card_four_41q42_q_ge sha256=b725a8deecdde3719a91c679f323e734fee72ad06da4f87d1b6903e1a89a80bc
-- simp.AI include begin: card_four_41q42_prime_factors_avoid_small sha256=7a3dc874e4b4b615a8158fdb2bcc568a63aca8bb3d8699c0ef7da5bca6694a01
theorem card_four_41q42_prime_factors_avoid_small (q N : ℕ) (hq : Nat.Prime q) (hq11 : 11 ≤ q)
    (hN : N = 41 * q + 42) (hcop : Nat.Coprime (42 * q) N)
    (hcard : 16 ≤ N.primeFactors.card) :
    ∀ r ∈ N.primeFactors, 5 ≤ r ∧ r ≠ 7 ∧ r ≠ q := by
  intro r hr
  have hp : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hrdvd : r ∣ N := (Nat.mem_primeFactors.mp hr).2.1
  have hndvd : ¬ (r ∣ 42 * q) := by
    intro hd
    have h1 : r ∣ Nat.gcd (42 * q) N := Nat.dvd_gcd hd hrdvd
    rw [hcop.gcd_eq_one] at h1
    have hle : r ≤ 1 := Nat.le_of_dvd (by norm_num) h1
    have h2le := hp.two_le
    omega
  have h2 : r ≠ 2 := by
    intro h
    apply hndvd
    rw [h]
    exact ⟨21 * q, by ring⟩
  have h3 : r ≠ 3 := by
    intro h
    apply hndvd
    rw [h]
    exact ⟨14 * q, by ring⟩
  have h7 : r ≠ 7 := by
    intro h
    apply hndvd
    rw [h]
    exact ⟨6 * q, by ring⟩
  have hqr : r ≠ q := by
    intro h
    apply hndvd
    rw [h]
    exact ⟨42, by ring⟩
  have hge : 5 ≤ r := by
    have h2le := hp.two_le
    rcases Nat.lt_or_ge r 5 with hlt | hge
    · have hcases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hcases with h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · rw [h] at hp
        norm_num at hp
    · exact hge
  exact ⟨hge, h7, hqr⟩
-- simp.AI include end: card_four_41q42_prime_factors_avoid_small

-- simp.AI include begin: card_four_41q42_q_lower_bound sha256=65b3bd9cdeee1cb1156602f132e4f22c94c04937366fa1266fe268fc03c450c7
-- simp.AI include begin: card_four_41q42_prime_factors_avoid_small sha256=7a3dc874e4b4b615a8158fdb2bcc568a63aca8bb3d8699c0ef7da5bca6694a01
theorem card_four_41q42_q_lower_bound (q N : ℕ) (hq : Nat.Prime q) (hq11 : 11 ≤ q)
    (hN : N = 41 * q + 42) (hsqN : Squarefree N) (hcop : Nat.Coprime (42 * q) N)
    (hcard : 16 ≤ N.primeFactors.card) : 5 ^ 16 ≤ N := by
  have havoid := card_four_41q42_prime_factors_avoid_small q N hq hq11 hN hcop hcard
  have key : ∀ s : Finset ℕ, (∀ r ∈ s, 5 ≤ r) → 5 ^ s.card ≤ ∏ r ∈ s, r := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a t ha ih =>
      intro hs
      have h1 : 5 ≤ a := hs a (Finset.mem_insert_self a t)
      have h2 : ∀ r ∈ t, 5 ≤ r := fun r hr => hs r (Finset.mem_insert_of_mem hr)
      have h3 : 5 ^ t.card ≤ ∏ r ∈ t, r := ih h2
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ,
        Nat.mul_comm (5 ^ t.card) 5]
      exact Nat.mul_le_mul h1 h3
  have hprod : 5 ^ N.primeFactors.card ≤ ∏ r ∈ N.primeFactors, r :=
    key N.primeFactors (fun r hr => (havoid r hr).1)
  have hNprod : ∏ r ∈ N.primeFactors, r = N := Nat.prod_primeFactors_of_squarefree hsqN
  calc 5 ^ 16 ≤ 5 ^ N.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
    _ ≤ ∏ r ∈ N.primeFactors, r := hprod
    _ = N := hNprod
-- simp.AI include end: card_four_41q42_q_lower_bound

theorem card_four_41q42_q_ge (q N : ℕ) (hq : Nat.Prime q) (hq11 : 11 ≤ q)
    (hN : N = 41 * q + 42) (hsqN : Squarefree N) (hcop : Nat.Coprime (42 * q) N)
    (hcard : 16 ≤ N.primeFactors.card) : 3721655868 ≤ q := by
  have h := card_four_41q42_q_lower_bound q N hq hq11 hN hsqN hcop hcard
  have h2 : (5 : ℕ) ^ 16 = 152587890625 := by norm_num
  rw [hN, h2] at h
  omega
-- simp.AI include end: card_four_41q42_q_ge

theorem cycle_41q42_q_ge_of_no_five (q N : ℕ) (hq : Nat.Prime q) (hq11 : 11 ≤ q)
    (hN : N = 41 * q + 42) (hN2 : 2 ≤ N) (hsqN : Squarefree N)
    (hcop : Nat.Coprime (42 * q) N) (hNM : (∑ r ∈ N.primeFactors, N / r) = 42 * q)
    (h7 : ∀ r ∈ N.primeFactors, 7 ≤ r) : 3721655868 ≤ q :=
  card_four_41q42_q_ge q N hq hq11 hN hsqN hcop
    (cycle_41q42_card_ge_sixteen (42 * q) N q hq hq11 rfl hN hN2 hsqN hNM h7)
-- simp.AI include end: cycle_41q42_q_ge_of_no_five

theorem no_cycle_41q42_cap43 (q N : ℕ) (hq : Nat.Prime q) (hq43 : 43 ≤ q)
    (hN : N = 41 * q + 42) (hN2 : 2 ≤ N) (hsqN : Squarefree N)
    (hcop : Nat.Coprime (42 * q) N) (hNM : (∑ r ∈ N.primeFactors, N / r) = 42 * q)
    (h5 : ∀ r ∈ N.primeFactors, 5 ≤ r) :
    (5 ∈ N.primeFactors → 15 ≤ N.primeFactors.card) ∧
      (5 ∉ N.primeFactors → 3721655868 ≤ q) := by
  constructor
  · intro hfive
    exact cycle_41q42_card_ge_fifteen_of_five_mem (42 * q) N q hq hq43 rfl hN hN2 hsqN hNM h5 hfive
  · intro hno5
    have h7 : ∀ r ∈ N.primeFactors, 7 ≤ r := by
      intro r hr
      have hpr : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
      have hge : 5 ≤ r := h5 r hr
      have hne : r ≠ 5 := fun h => hno5 (h ▸ hr)
      have h2 := hpr.two_le
      have hr6 : r ≠ 6 := by
        intro h
        rw [h] at hpr
        exact absurd hpr (by decide)
      omega
    exact cycle_41q42_q_ge_of_no_five q N hq (by omega) hN hN2 hsqN hcop hNM h7
