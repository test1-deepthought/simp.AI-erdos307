import Mathlib

-- simp.AI include begin: card_ge_five_of_cycle_successor_card_le_two sha256=822375ddba39e2d7a226f0a168fd411ed387d981f3387019318677cc00fa763d
-- Cycle-side cardinality: if one side of a squarefree derivative 2-cycle has at
-- most two prime factors, the reciprocal sum on the other side is at least 6/5,
-- which forces at least five distinct prime factors there.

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

-- simp.AI include begin: recip_sum_le_five_sixths_of_card_le_two sha256=d7e61f88edff6a373e22c4fa80892643ccc8a04323ac902dfc86e289894a5f90
-- simp.AI include begin: card_two_recip_le sha256=357de780e82ea52b27eaa355ed9f7af26703beef5210c49e8208f27a1bf83954
theorem no_two_prime_recip (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (p : ℚ)⁻¹ * (q : ℚ)⁻¹ ≠ 1 / 2 := by
  intro h
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hpq : (2 : ℚ) = (p : ℚ) * (q : ℚ) := by
    field_simp at h
    linarith
  have hpq' : p * q = 2 := by
    have : ((2 : ℚ)) = ((p * q : ℕ) : ℚ) := by push_cast; exact hpq
    exact_mod_cast this.symm
  have hp2 : p = 2 := by
    have hdvd : p ∣ 2 := ⟨q, hpq'.symm⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h1
    · exact absurd h1 hp.ne_one
    · exact h1
  have hq1 : q = 1 := by
    rw [hp2] at hpq'
    omega
  exact hq.ne_one hq1

theorem card_two_recip_le (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    (p : ℚ)⁻¹ + (q : ℚ)⁻¹ ≤ 5 / 6 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hq3 : 3 ≤ q := by omega
    have h1 : ((p : ℚ))⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
    have h2 : ((q : ℚ))⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq3)
    linarith
  · have hp3 : 3 ≤ p := by omega
    have h1 : ((q : ℚ))⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hq2)
    have h2 : ((p : ℚ))⁻¹ ≤ (3 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp3)
    linarith
-- simp.AI include end: card_two_recip_le

theorem recip_sum_le_five_sixths_of_card_le_two (N : ℕ) (hcard : N.primeFactors.card ≤ 2) :
    (∑ p ∈ N.primeFactors, (p : ℚ)⁻¹) ≤ 5 / 6 := by
  have hsplit : N.primeFactors.card = 0 ∨ N.primeFactors.card = 1 ∨ N.primeFactors.card = 2 := by omega
  rcases hsplit with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]
    norm_num
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hpa : Nat.Prime a := by
      have hmem : a ∈ N.primeFactors := by rw [ha]; simp
      exact (Nat.mem_primeFactors.mp hmem).1
    have ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast hpa.two_le
    rw [ha, Finset.sum_singleton]
    have hle : ((a : ℚ))⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) ha2
    linarith
  · obtain ⟨a, b, hab, hT⟩ := Finset.card_eq_two.mp h2
    have hpa : Nat.Prime a := by
      have hmem : a ∈ N.primeFactors := by rw [hT]; simp
      exact (Nat.mem_primeFactors.mp hmem).1
    have hpb : Nat.Prime b := by
      have hmem : b ∈ N.primeFactors := by rw [hT]; simp
      exact (Nat.mem_primeFactors.mp hmem).1
    rw [hT, Finset.sum_pair hab]
    exact card_two_recip_le a b hpa hpb hab
-- simp.AI include end: recip_sum_le_five_sixths_of_card_le_two

-- simp.AI include begin: sum_inv_prime_card_le_four sha256=f74519d44343159a30cb0232ff7d03c3d1238f97cc2eb46753236899b237bdaa
-- Reciprocal envelope for prime sets with at most four elements:
-- at most 1/2 + 1/3 + 1/5 + 1/7 = 247/210 < 6/5.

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

theorem sum_inv_prime_card_le_four (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card ≤ 4) : (∑ p ∈ P, (p : ℚ)⁻¹) ≤ 247 / 210 := by
  have hle := sum_inv_le_nth Nat.Prime Nat.infinite_setOf_prime (fun x hx => hx.pos)
    P.card P rfl hP
  have hmono : (∑ i ∈ Finset.range P.card, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹)
      ≤ ∑ i ∈ Finset.range 4, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard) ?_
    intro x _ _; positivity
  have hA := nth_values.1
  have h0 : Nat.nth Nat.Prime 0 = 2 := hA.1
  have h1 : Nat.nth Nat.Prime 1 = 3 := hA.2.1
  have h2 : Nat.nth Nat.Prime 2 = 5 := hA.2.2.1
  have h3 : Nat.nth Nat.Prime 3 = 7 := hA.2.2.2.1
  have h4 : (∑ i ∈ Finset.range 4, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹) = 247 / 210 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [h0, h1, h2, h3]
    norm_num
  linarith
-- simp.AI include end: sum_inv_prime_card_le_four

theorem card_ge_five_of_cycle_successor_card_le_two (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card ≤ 2) :
    5 ≤ M.primeFactors.card := by
  obtain ⟨hSM_eq, hSN_eq, hprod⟩ :=
    recip_sum_eq_div_of_cycle M N hM hN hsqM hsqN hMN hNM
  have hSN := recip_sum_le_five_sixths_of_card_le_two N hcardN
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
  have hSNpos : (0 : ℚ) < ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
    rw [hSN_eq]; exact div_pos hMpos hNpos
  have hSM : (6 : ℚ) / 5 ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
    have hinv : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
        = 1 / (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) := by
      rw [eq_div_iff hSNpos.ne']
      linarith [hprod]
    rw [hinv]
    have h := one_div_le_one_div_of_le
      (a := ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) (b := 5 / 6) hSNpos hSN
    norm_num at h
    simpa [one_div] using h
  by_contra hcon
  have hcardM : M.primeFactors.card ≤ 4 := by omega
  have hle := sum_inv_prime_card_le_four M.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hcardM
  have hnum : (247 : ℚ) / 210 < 6 / 5 := by norm_num
  linarith
-- simp.AI include end: card_ge_five_of_cycle_successor_card_le_two

theorem cycle_two_element_side_other_card_ge_five (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardN : N.primeFactors.card = 2) :
    5 ≤ M.primeFactors.card :=
  card_ge_five_of_cycle_successor_card_le_two M N hM hN hsqM hsqN hMN hNM (by omega)
