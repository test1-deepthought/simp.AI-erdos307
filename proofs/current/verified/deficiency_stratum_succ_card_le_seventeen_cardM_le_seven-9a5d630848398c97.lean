import Mathlib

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

-- simp.AI include begin: recip_sum_le_first_primes sha256=3d92ecad4caab1cc8a9929d51ef2547bea4f66ec983b050e659a99d9399a2550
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
theorem recip_sum_le_first_primes (K : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card ≤ K) :
    (∑ p ∈ P, (p : ℚ)⁻¹) ≤ ∑ i ∈ Finset.range K, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hpos : ∀ x : ℕ, Nat.Prime x → 0 < x := fun x hx => hx.pos
  have hmain := sum_inv_le_nth Nat.Prime hinf hpos P.card P rfl hP
  refine le_trans hmain ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
    (fun i _ _ => by positivity)
-- simp.AI include end: recip_sum_le_first_primes

-- simp.AI include begin: recip_sum_le_seven_envelope sha256=eee2ba73e2b382f54cca1236c8d3b14bf57c1c4d8f58e0a8df937270b440cc4f
-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
theorem recip_sum_le_seven_envelope (K : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : P.card ≤ K) (hK : 1 ≤ K) (hmin : ∀ p ∈ P, 7 ≤ p) :
    (∑ p ∈ P, (p : ℚ)⁻¹)
      ≤ ∑ i ∈ Finset.range K, ((Nat.nth (fun n => Nat.Prime n ∧ 7 ≤ n) i : ℕ) : ℚ)⁻¹ := by
  have hinf : (Set.ofPred (fun n : ℕ => Nat.Prime n ∧ 7 ≤ n)).Infinite := by
    have heq : Set.ofPred (fun n : ℕ => Nat.Prime n ∧ 7 ≤ n)
        = {n : ℕ | Nat.Prime n} \ ((Finset.range 7 : Finset ℕ) : Set ℕ) := by
      ext n
      simp only [Set.ofPred, Set.mem_setOf_eq, Set.mem_diff, Finset.coe_range, Set.mem_Iio,
        Finset.mem_range]
      constructor
      · rintro ⟨hp, h7⟩; exact ⟨hp, by omega⟩
      · rintro ⟨hp, h7⟩; exact ⟨hp, by omega⟩
    rw [heq]
    exact Nat.infinite_setOf_prime.diff (Finset.finite_toSet _)
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ 7 ≤ x) → 0 < x := fun x hx => hx.1.pos
  have hmain := sum_inv_le_nth (fun n : ℕ => Nat.Prime n ∧ 7 ≤ n) hinf hpos P.card P rfl
    (fun p hp => ⟨hP p hp, hmin p hp⟩)
  refine le_trans hmain ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
    (fun i _ _ => by positivity)
-- simp.AI include end: recip_sum_le_seven_envelope
theorem deficiency_stratum_succ_card_le_seventeen_cardM_le_seven (M N : ℕ) (hM : 2 ≤ M)
    (hN : 2 ≤ N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hexcess : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) (hcardM : M.primeFactors.card ≤ 7)
    (hcardN : N.primeFactors.card ≤ 17) (hmin : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    (∑ q ∈ N.primeFactors, N / q) < M := by
  set a : ℚ := 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 with ha
  set b : ℚ := 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 + 1 / 29 + 1 / 31 + 1 / 37
    + 1 / 41 + 1 / 43 + 1 / 47 + 1 / 53 + 1 / 59 + 1 / 61 + 1 / 67 + 1 / 71 with hb
  have hMq : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hNq : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hSM : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = (N : ℚ) / M := by
    rw [inv_sum_eq_div M hM hsqM, hMN]
  have hSN : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹)
      = ((∑ q ∈ N.primeFactors, N / q : ℕ) : ℚ) / N := inv_sum_eq_div N hN hsqN
  have key : ∀ (i m : ℕ), (Nat.Prime m ∧ 7 ≤ m) →
      Nat.count (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) m = i →
      Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) i = m := by
    intro i m hm hc
    rw [← hc]
    exact Nat.nth_count hm
  have keyP : ∀ (i m : ℕ), Nat.Prime m → Nat.count (fun x : ℕ => Nat.Prime x) m = i →
      Nat.nth (fun x : ℕ => Nat.Prime x) i = m := by
    intro i m hm hc
    rw [← hc]
    exact Nat.nth_count hm
  have hA : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) ≤ a := by
    have h := recip_sum_le_first_primes 7 M.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) hcardM
    refine le_trans h ?_
    have n0 : Nat.nth (fun x : ℕ => Nat.Prime x) 0 = 2 := keyP 0 2 (by decide) (by decide)
    have n1 : Nat.nth (fun x : ℕ => Nat.Prime x) 1 = 3 := keyP 1 3 (by decide) (by decide)
    have n2 : Nat.nth (fun x : ℕ => Nat.Prime x) 2 = 5 := keyP 2 5 (by decide) (by decide)
    have n3 : Nat.nth (fun x : ℕ => Nat.Prime x) 3 = 7 := keyP 3 7 (by decide) (by decide)
    have n4 : Nat.nth (fun x : ℕ => Nat.Prime x) 4 = 11 := keyP 4 11 (by decide) (by decide)
    have n5 : Nat.nth (fun x : ℕ => Nat.Prime x) 5 = 13 := keyP 5 13 (by decide) (by decide)
    have n6 : Nat.nth (fun x : ℕ => Nat.Prime x) 6 = 17 := keyP 6 17 (by decide) (by decide)
    rw [ha]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, n0, n1, n2, n3, n4, n5, n6,
      Nat.cast_ofNat]
    norm_num
  have hB : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) ≤ b := by
    have h := recip_sum_le_seven_envelope 17 N.primeFactors
      (fun q hq => Nat.prime_of_mem_primeFactors hq) hcardN (by norm_num) hmin
    refine le_trans h ?_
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
    have m10 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 10 = 43 :=
      key 10 43 (by decide) (by decide)
    have m11 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 11 = 47 :=
      key 11 47 (by decide) (by decide)
    have m12 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 12 = 53 :=
      key 12 53 (by decide) (by decide)
    have m13 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 13 = 59 :=
      key 13 59 (by decide) (by decide)
    have m14 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 14 = 61 :=
      key 14 61 (by decide) (by decide)
    have m15 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 15 = 67 :=
      key 15 67 (by decide) (by decide)
    have m16 : Nat.nth (fun x : ℕ => Nat.Prime x ∧ 7 ≤ x) 16 = 71 :=
      key 16 71 (by decide) (by decide)
    rw [hb]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6, m7,
      m8, m9, m10, m11, m12, m13, m14, m15, m16, Nat.cast_ofNat]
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
