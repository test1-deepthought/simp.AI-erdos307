import Mathlib

theorem env_nth (r : ℕ → Prop) [DecidablePred r] (hinf : (Set.ofPred r).Infinite)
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

theorem sum_inv_le_seven_card_five (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (h7 : ∀ q ∈ S, 7 ≤ q)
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
  have h := env_nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) hinf hpos S.card S rfl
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
