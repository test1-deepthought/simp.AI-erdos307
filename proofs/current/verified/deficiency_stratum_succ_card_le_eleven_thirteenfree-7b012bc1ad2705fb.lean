import Mathlib

set_option maxRecDepth 1000000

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
theorem deficiency_stratum_succ_card_le_eleven_thirteenfree
    (M N : ℕ) (hM : 2 ≤ M) (hsqM : Squarefree M) (hN : 2 ≤ N) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hcardM : M.primeFactors.card ≤ 25)
    (hcardN : N.primeFactors.card ≤ 11)
    (h11 : ∀ q ∈ N.primeFactors, 11 ≤ q) :
    (∑ q ∈ N.primeFactors, N / q) < M := by
  have hpinf : (Set.ofPred (fun x : ℕ => Nat.Prime x)).Infinite := Nat.infinite_setOf_prime
  have hppos : ∀ x, Nat.Prime x → 0 < x := fun x hx => hx.pos
  have keyp : ∀ (i m : ℕ), Nat.Prime m →
      Nat.count (fun x : ℕ => Nat.Prime x) m = i →
      Nat.nth (fun x : ℕ => Nat.Prime x) i = m := by
    intro i m hm hcnt
    rw [← hcnt]
    exact Nat.nth_count hm
  have hn0 : Nat.nth (fun x : ℕ => Nat.Prime x) 0 = 2 := keyp 0 2 (by decide) (by decide)
  have hn1 : Nat.nth (fun x : ℕ => Nat.Prime x) 1 = 3 := keyp 1 3 (by decide) (by decide)
  have hn2 : Nat.nth (fun x : ℕ => Nat.Prime x) 2 = 5 := keyp 2 5 (by decide) (by decide)
  have hn3 : Nat.nth (fun x : ℕ => Nat.Prime x) 3 = 7 := keyp 3 7 (by decide) (by decide)
  have hn4 : Nat.nth (fun x : ℕ => Nat.Prime x) 4 = 11 := keyp 4 11 (by decide) (by decide)
  have hn5 : Nat.nth (fun x : ℕ => Nat.Prime x) 5 = 13 := keyp 5 13 (by decide) (by decide)
  have hn6 : Nat.nth (fun x : ℕ => Nat.Prime x) 6 = 17 := keyp 6 17 (by decide) (by decide)
  have hn7 : Nat.nth (fun x : ℕ => Nat.Prime x) 7 = 19 := keyp 7 19 (by decide) (by decide)
  have hn8 : Nat.nth (fun x : ℕ => Nat.Prime x) 8 = 23 := keyp 8 23 (by decide) (by decide)
  have hn9 : Nat.nth (fun x : ℕ => Nat.Prime x) 9 = 29 := keyp 9 29 (by decide) (by decide)
  have hn10 : Nat.nth (fun x : ℕ => Nat.Prime x) 10 = 31 := keyp 10 31 (by decide) (by decide)
  have hn11 : Nat.nth (fun x : ℕ => Nat.Prime x) 11 = 37 := keyp 11 37 (by decide) (by decide)
  have hn12 : Nat.nth (fun x : ℕ => Nat.Prime x) 12 = 41 := keyp 12 41 (by decide) (by decide)
  have hn13 : Nat.nth (fun x : ℕ => Nat.Prime x) 13 = 43 := keyp 13 43 (by decide) (by decide)
  have hn14 : Nat.nth (fun x : ℕ => Nat.Prime x) 14 = 47 := keyp 14 47 (by decide) (by decide)
  have hn15 : Nat.nth (fun x : ℕ => Nat.Prime x) 15 = 53 := keyp 15 53 (by decide) (by decide)
  have hn16 : Nat.nth (fun x : ℕ => Nat.Prime x) 16 = 59 := keyp 16 59 (by decide) (by decide)
  have hn17 : Nat.nth (fun x : ℕ => Nat.Prime x) 17 = 61 := keyp 17 61 (by decide) (by decide)
  have hn18 : Nat.nth (fun x : ℕ => Nat.Prime x) 18 = 67 := keyp 18 67 (by decide) (by decide)
  have hn19 : Nat.nth (fun x : ℕ => Nat.Prime x) 19 = 71 := keyp 19 71 (by decide) (by decide)
  have hn20 : Nat.nth (fun x : ℕ => Nat.Prime x) 20 = 73 := keyp 20 73 (by decide) (by decide)
  have hn21 : Nat.nth (fun x : ℕ => Nat.Prime x) 21 = 79 := keyp 21 79 (by decide) (by decide)
  have hn22 : Nat.nth (fun x : ℕ => Nat.Prime x) 22 = 83 := keyp 22 83 (by decide) (by decide)
  have hn23 : Nat.nth (fun x : ℕ => Nat.Prime x) 23 = 89 := keyp 23 89 (by decide) (by decide)
  have hn24 : Nat.nth (fun x : ℕ => Nat.Prime x) 24 = 97 := keyp 24 97 (by decide) (by decide)
  have hSM : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 25, ((Nat.nth (fun x : ℕ => Nat.Prime x) i : ℕ) : ℚ)⁻¹ := by
    have h := env_nth_seven (fun x : ℕ => Nat.Prime x) hpinf hppos M.primeFactors.card
      M.primeFactors rfl (fun p hp => Nat.prime_of_mem_primeFactors hp)
    refine le_trans h ?_
    have hsub : Finset.range M.primeFactors.card ⊆ Finset.range 25 := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
  have hginf : (Set.ofPred (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x)).Infinite := by
    have hA : (Set.ofPred (fun x : ℕ => Nat.Prime x)).Infinite := hpinf
    have hB : (Set.Iio 11).Finite := Set.finite_Iio 11
    have hD : (Set.ofPred (fun x : ℕ => Nat.Prime x) \ Set.Iio 11).Infinite := hA.diff hB
    refine hD.mono ?_
    intro x hx
    have h1 : Nat.Prime x := by simpa using hx.1
    have h2 : ¬ x < 11 := by simpa using hx.2
    exact ⟨h1, by omega⟩
  have hgpos : ∀ x, (Nat.Prime x ∧ 11 ≤ x) → 0 < x := fun x hx => hx.1.pos
  have keyg : ∀ (i m : ℕ), (Nat.Prime m ∧ 11 ≤ m) →
      Nat.count (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) m = i →
      Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) i = m := by
    intro i m hm hcnt
    rw [← hcnt]
    exact Nat.nth_count hm
  have ng0 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) 0 = 11 :=
    keyg 0 11 (by decide) (by decide)
  have ng1 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) 1 = 13 :=
    keyg 1 13 (by decide) (by decide)
  have ng2 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) 2 = 17 :=
    keyg 2 17 (by decide) (by decide)
  have ng3 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) 3 = 19 :=
    keyg 3 19 (by decide) (by decide)
  have ng4 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) 4 = 23 :=
    keyg 4 23 (by decide) (by decide)
  have ng5 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) 5 = 29 :=
    keyg 5 29 (by decide) (by decide)
  have ng6 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) 6 = 31 :=
    keyg 6 31 (by decide) (by decide)
  have ng7 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) 7 = 37 :=
    keyg 7 37 (by decide) (by decide)
  have ng8 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) 8 = 41 :=
    keyg 8 41 (by decide) (by decide)
  have ng9 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) 9 = 43 :=
    keyg 9 43 (by decide) (by decide)
  have ng10 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) 10 = 47 :=
    keyg 10 47 (by decide) (by decide)
  have hSN : ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 11, ((Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) i : ℕ) : ℚ)⁻¹ := by
    have h := env_nth_seven (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) hginf hgpos N.primeFactors.card
      N.primeFactors rfl (fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, h11 q hq⟩)
    refine le_trans h ?_
    have hsub : Finset.range N.primeFactors.card ⊆ Finset.range 11 := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
  have hnum : (∑ i ∈ Finset.range 25, ((Nat.nth (fun x : ℕ => Nat.Prime x) i : ℕ) : ℚ)⁻¹)
      * (∑ i ∈ Finset.range 11,
          ((Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) i : ℕ) : ℚ)⁻¹) < 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hn0, hn1, hn2, hn3, hn4, hn5,
      hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15, hn16, hn17, hn18, hn19, hn20,
      hn21, hn22, hn23, hn24, ng0, ng1, ng2, ng3, ng4, ng5, ng6, ng7, ng8, ng9, ng10,
      Nat.cast_ofNat]
    norm_num
  have hprod : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) * (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) < 1 := by
    have hSMpos : (0 : ℚ) ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ :=
      Finset.sum_nonneg (fun p _ => by positivity)
    have hSNpos : (0 : ℚ) ≤ ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ :=
      Finset.sum_nonneg (fun q _ => by positivity)
    have hT1 : (0 : ℚ) ≤ ∑ i ∈ Finset.range 11,
        ((Nat.nth (fun x : ℕ => Nat.Prime x ∧ 11 ≤ x) i : ℕ) : ℚ)⁻¹ :=
      Finset.sum_nonneg (fun i _ => by positivity)
    nlinarith [hSM, hSN, hnum, hSMpos, hSNpos, hT1]
  have hMeq : (N : ℚ) = (M : ℚ) * ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
    have h := inv_sum_eq_div M hM hsqM
    rw [hMN] at h
    have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
    rw [h]
    field_simp
  have hDN : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ)
      = (N : ℚ) * ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
    have h := inv_sum_eq_div N hN hsqN
    have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
    rw [h]
    field_simp
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hlt : ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) < (M : ℚ) := by
    rw [hDN, hMeq]
    have hmul := mul_lt_mul_of_pos_left hprod hMpos
    nlinarith [hmul]
  exact_mod_cast hlt
