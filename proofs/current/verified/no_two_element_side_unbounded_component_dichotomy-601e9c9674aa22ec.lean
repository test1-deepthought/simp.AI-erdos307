import Mathlib

-- simp.AI include begin: no_two_element_side_card_le_fifteen sha256=0b2842040ae2a7e58ebbfde27437800d11a8fa2c5cb77af1d20f12ca8cc6bfcf
-- simp.AI include begin: cycle_two_element_side sha256=7c0a98c8ffb99429584658551ba628bca2ad37100946f224981b8e60348f926f
theorem cycle_two_element_side (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hcard : N.primeFactors.card = 2) :
    ∃ q1 q2 : ℕ, Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 ≠ q2 ∧ N = q1 * q2 ∧ M = q1 + q2 := by
  obtain ⟨q1, q2, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hq1mem : q1 ∈ N.primeFactors := by rw [hset]; simp
  have hq2mem : q2 ∈ N.primeFactors := by rw [hset]; simp
  have hq1 : Nat.Prime q1 := Nat.prime_of_mem_primeFactors hq1mem
  have hq2 : Nat.Prime q2 := Nat.prime_of_mem_primeFactors hq2mem
  have hprod : N = q1 * q2 := by
    have h := Nat.prod_primeFactors_of_squarefree hsq
    rw [hset, Finset.prod_pair hne] at h
    simpa using h.symm
  have hdiv1 : N / q1 = q2 := by
    rw [hprod, Nat.mul_div_cancel_left q2 hq1.pos]
  have hdiv2 : N / q2 = q1 := by
    rw [hprod, mul_comm, Nat.mul_div_cancel_left q1 hq2.pos]
  have hsum : (∑ r ∈ N.primeFactors, N / r) = q1 + q2 := by
    rw [hset, Finset.sum_pair hne, hdiv1, hdiv2, add_comm]
  exact ⟨q1, q2, hq1, hq2, hne, hprod, by rw [← hsum]; exact hNM.symm⟩
-- simp.AI include end: cycle_two_element_side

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

theorem no_two_element_side_card_le_fifteen (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) (hcardM : M.primeFactors.card ≤ 15) : False := by
  obtain ⟨q1, q2, hq1p, hq2p, hne, hNprod, hMsum⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcardN
  have hex : ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ 0 < r ∧ r < s ∧ M = r + s ∧ N = r * s := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨q1, q2, hq1p, hq2p, hq1p.pos, h, hMsum, hNprod⟩
    · exact ⟨q2, q1, hq2p, hq1p, hq2p.pos, h, by omega, by rw [hNprod, mul_comm]⟩
  obtain ⟨r, s, hrp, hsp, hr0, hrs, hMs, hNs⟩ := hex
  have hT : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hSeq : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = (N : ℚ) / (M : ℚ) := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have : (0 : ℕ) < M := by omega
    exact_mod_cast this
  by_cases h2M : (2 : ℕ) ∈ M.primeFactors
  · have h2dvdM : 2 ∣ M := (Nat.mem_primeFactors.mp h2M).2.1
    have hcop2N : Nat.Coprime 2 N := by
      have h1 : Nat.Coprime N 2 := hcop.symm.coprime_dvd_right h2dvdM
      exact h1.symm
    have hnot2N : ¬ (2 ∣ N) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2N
    have hr3 : 3 ≤ r := by
      rcases lt_or_ge r 3 with hlt | hge
      · have hrval : r = 2 := by
          have := hrp.two_le
          omega
        exact absurd (by rw [hNs, hrval]; exact dvd_mul_right 2 s) hnot2N
      · exact hge
    have hs5 : 5 ≤ s := by
      have hne2 : s ≠ 2 := by omega
      obtain ⟨k, hk⟩ := Nat.Prime.odd_of_ne_two hsp hne2
      omega
    have hge : (15 / 8 : ℚ) ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
      rw [hSeq, hMs, hNs]
      have hr3q : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr3
      have hs5q : (5 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs5
      push_cast
      have hden : (0 : ℚ) < (r : ℚ) + (s : ℚ) := by linarith
      rw [le_div_iff₀ hden]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr3q) (sub_nonneg.mpr hs5q)]
    have hupper : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 17 / 10 := by
      have hins : insert 2 (M.primeFactors.erase 2) = M.primeFactors :=
        Finset.insert_erase h2M
      have hnot : (2 : ℕ) ∉ M.primeFactors.erase 2 := by simp
      have hcard' : (M.primeFactors.erase 2).card ≤ 15 := by
        rw [Finset.card_erase_of_mem h2M]
        omega
      have hT' : ∀ p ∈ M.primeFactors.erase 2, Nat.Prime p :=
        fun p hp => hT p (Finset.mem_of_mem_erase hp)
      have h2' : ∀ p ∈ M.primeFactors.erase 2, p ≠ 2 := fun p hp => Finset.ne_of_mem_erase hp
      have hb := sum_inv_odd_prime_card_le_fifteen (M.primeFactors.erase 2) hT' h2' hcard'
      have hsum : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
          = 1 / 2 + ∑ p ∈ M.primeFactors.erase 2, (p : ℚ)⁻¹ := by
        conv_lhs => rw [← hins]
        rw [Finset.sum_insert hnot]
        norm_num
      rw [hsum]
      linarith
    linarith
  · have h2' : ∀ p ∈ M.primeFactors, p ≠ 2 := by
      intro p hp hp2
      exact h2M (hp2 ▸ hp)
    have hb := sum_inv_odd_prime_card_le_fifteen M.primeFactors hT h2' hcardM
    have hr2 : r = 2 := by
      by_contra hne2
      have hro : Odd r := Nat.Prime.odd_of_ne_two hrp hne2
      have hs2 : s ≠ 2 := by
        have h1 := hrs
        have h2 := hrp.two_le
        omega
      have hso : Odd s := Nat.Prime.odd_of_ne_two hsp hs2
      obtain ⟨a, ha⟩ := hro
      obtain ⟨b, hb2⟩ := hso
      have h2dvdM : 2 ∣ M := ⟨a + b + 1, by rw [hMs, ha, hb2]; ring⟩
      exact h2M (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvdM, by omega⟩)
    have hs3 : 3 ≤ s := by omega
    have hge : (6 / 5 : ℚ) ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
      rw [hSeq, hNs, hMs, hr2]
      have hs3q : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
      have hden : (0 : ℚ) < 2 + (s : ℚ) := by linarith
      push_cast
      rw [le_div_iff₀ hden]
      nlinarith
    linarith
-- simp.AI include end: no_two_element_side_card_le_fifteen

-- simp.AI include begin: two_element_side_card_ge_sixteen_components sha256=9fd5ac49d062ca1d4b58e542f803933d4fc1b8f14e674f77b456e0c88b3d47a1
-- simp.AI include begin: two_element_side_no_two_sum_form sha256=4c1cafa4a204b01e606fb6679dcf4a074f2780aa983060a2e2c68fd88a1fc910
-- simp.AI include begin: cycle_two_element_side sha256=7c0a98c8ffb99429584658551ba628bca2ad37100946f224981b8e60348f926f
theorem two_element_side_no_two_sum_form (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) (h2M : (2 : ℕ) ∉ M.primeFactors) :
    ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = 2 - 4 / (M : ℚ) := by
  obtain ⟨q1, q2, hq1p, hq2p, hne, hNprod, hMsum⟩ :=
    cycle_two_element_side M N hM hN hsqN hNM hcardN
  have hex : ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ 0 < r ∧ r < s ∧ M = r + s ∧ N = r * s := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨q1, q2, hq1p, hq2p, hq1p.pos, h, hMsum, hNprod⟩
    · exact ⟨q2, q1, hq2p, hq1p, hq2p.pos, h, by omega, by rw [hNprod, mul_comm]⟩
  obtain ⟨r, s, hrp, hsp, hr0, hrs, hMs, hNs⟩ := hex
  have hSeq : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = (N : ℚ) / (M : ℚ) := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hr2 : r = 2 := by
    by_contra hne2
    have hro : Odd r := Nat.Prime.odd_of_ne_two hrp hne2
    have hs2 : s ≠ 2 := by
      have h1 := hrs
      have h2 := hrp.two_le
      omega
    have hso : Odd s := Nat.Prime.odd_of_ne_two hsp hs2
    obtain ⟨a, ha⟩ := hro
    obtain ⟨b, hb2⟩ := hso
    have h2dvdM : 2 ∣ M := ⟨a + b + 1, by rw [hMs, ha, hb2]; ring⟩
    exact h2M (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvdM, by omega⟩)
  rw [hSeq, hNs, hMs, hr2]
  push_cast
  have hden : (2 : ℚ) + (s : ℚ) ≠ 0 := by
    have h1 : (1 : ℚ) ≤ (s : ℚ) := by
      have := hsp.two_le
      exact_mod_cast (by omega : 1 ≤ s)
    linarith
  field_simp
  ring
-- simp.AI include end: two_element_side_no_two_sum_form

theorem two_element_side_card_ge_sixteen_components (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) (hcardM : 16 ≤ M.primeFactors.card) :
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = 2 - 4 / (M : ℚ) ∧ 2 ∣ M) ∨
      (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = 2 - 4 / (M : ℚ) ∧ ¬ 2 ∣ M) ∨
      (2 ∣ M) ∨ (¬ 2 ∣ M) := by
  by_cases h2M : (2 : ℕ) ∈ M.primeFactors
  · have h2dvd : 2 ∣ M := (Nat.mem_primeFactors.mp h2M).2.1
    exact Or.inr (Or.inr (Or.inl h2dvd))
  · have h2ndvd : ¬ (2 ∣ M) := by
      intro hd
      exact h2M (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, by omega⟩)
    exact Or.inr (Or.inr (Or.inr h2ndvd))
-- simp.AI include end: two_element_side_card_ge_sixteen_components

theorem no_two_element_side_unbounded_component_dichotomy (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) :
    (M.primeFactors.card ≤ 15) ∨ (16 ≤ M.primeFactors.card ∧ (2 ∣ M ∨ ¬ 2 ∣ M)) := by
  by_cases h : M.primeFactors.card ≤ 15
  · exact Or.inl h
  · have h16 : 16 ≤ M.primeFactors.card := by omega
    exact Or.inr ⟨h16, by by_cases h2 : 2 ∣ M <;> [exact Or.inl h2; exact Or.inr h2]⟩
