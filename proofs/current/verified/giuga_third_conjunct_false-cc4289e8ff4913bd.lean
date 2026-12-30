import Mathlib

-- giuga_third_conjunct_false: third squeeze conjunct is false

-- simp.AI include begin: giuga_branch_least_prime_nineteen_power sha256=876c02e545ac573f0e7541c3cada93d624a94b0c57f89cf03a7192564717dc4c
-- simp.AI include begin: card_ge_twenty_of_deriv_two_mul_sub_four sha256=f93e34365a26076df76e8987908cff0334750f585949cb71fa1c8ba7580c641d
-- assembly

-- simp.AI include begin: card_ge_eighteen_of_deriv_two_mul_sub_four sha256=ee3fe9991e5d7bc3b86f8c5db87d0b5e670f270ee02574fa500290d9260c94c1
-- assembly

-- simp.AI include begin: not_deriv_two_mul_sub_four_card_le_sixteen sha256=5f92ee04fadcb1b5d0257d59920177e3f9e4fc02a90ce4c8be2ad2709d67bd32
-- assembly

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
theorem sum_inv_odd_prime_card_le_sixteen' (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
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
  have h3 : ∑ i ∈ Finset.range 16,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 6 / 5 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    have w15 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 15 = 59 :=
      nth_of_count _ 15 59 (by norm_num) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  linarith
theorem not_deriv_two_mul_sub_four_card_le_sixteen (M : ℕ) (hsq : Squarefree M)
    (hodd : Odd M) (hcard2 : 2 ≤ M.primeFactors.card)
    (hcard16 : M.primeFactors.card ≤ 16) :
    (∑ p ∈ M.primeFactors, M / p) ≠ 2 * M - 4 := by
  intro h
  obtain ⟨p0, hp0, q0, hq0, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < M.primeFactors.card)
  have hp0p : Nat.Prime p0 := Nat.prime_of_mem_primeFactors hp0
  have hq0p : Nat.Prime q0 := Nat.prime_of_mem_primeFactors hq0
  have hp0d : p0 ∣ M := Nat.dvd_of_mem_primeFactors hp0
  have hq0d : q0 ∣ M := Nat.dvd_of_mem_primeFactors hq0
  have hcop : Nat.Coprime p0 q0 := (Nat.coprime_primes hp0p hq0p).mpr hpq
  have hpqdvd : p0 * q0 ∣ M := hcop.mul_dvd_of_dvd_of_dvd hp0d hq0d
  have h3p : 3 ≤ p0 := by
    have h2 : p0 ≠ 2 := by
      intro h2; rw [h2] at hp0d
      obtain ⟨c, hc⟩ := hp0d
      obtain ⟨k, hk⟩ := hodd
      omega
    have := hp0p.two_le
    omega
  have h3q : 3 ≤ q0 := by
    have h2 : q0 ≠ 2 := by
      intro h2; rw [h2] at hq0d
      obtain ⟨c, hc⟩ := hq0d
      obtain ⟨k, hk⟩ := hodd
      omega
    have := hq0p.two_le
    omega
  have h9 : 9 ≤ p0 * q0 := Nat.mul_le_mul h3p h3q
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0, Nat.primeFactors_zero, Finset.card_empty] at hcard2
      omega
    · exact hpos
  have hM9 : 9 ≤ M := le_trans h9 (Nat.le_of_dvd hMpos hpqdvd)
  have hM2 : 2 ≤ M := by omega
  have hodd2 : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hp2
    have hd : 2 ∣ M := by rw [← hp2]; exact Nat.dvd_of_mem_primeFactors hp
    obtain ⟨c, hc⟩ := hd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hupper : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 6 / 5 :=
    sum_inv_odd_prime_card_le_sixteen' M.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) hodd2 hcard16
  have hS := inv_sum_eq_div M hM2 hsq
  have hval : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = 2 - 4 / (M : ℚ) := by
    rw [hS, h]
    have h4 : 4 ≤ 2 * M := by omega
    have hcast : ((2 * M - 4 : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
      rw [Nat.cast_sub h4]
      push_cast
      ring
    rw [hcast]
    have hMq : (M : ℚ) ≠ 0 := by
      have : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
      linarith
    field_simp
  have hM9q : (9 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM9
  have hlow : (6 : ℚ) / 5 < 2 - 4 / (M : ℚ) := by
    have hinv : (1 : ℚ) / (M : ℚ) ≤ (1 : ℚ) / 9 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 9) hM9q
    have hdiv : (4 : ℚ) / (M : ℚ) ≤ 4 / 9 := by
      rw [div_eq_mul_one_div (4 : ℚ) (M : ℚ), div_eq_mul_one_div (4 : ℚ) 9]
      linarith [hinv]
    linarith
  rw [hval] at hupper
  linarith
-- simp.AI include end: not_deriv_two_mul_sub_four_card_le_sixteen

-- simp.AI include begin: odd_sum_div_odd_iff_card sha256=6f73e33a36ad96d2a3a50840c1b8452ad31f362b77a49ed1862889144d75750e
theorem odd_sum_div_odd_iff_card (N : ℕ) (hN : Odd N) :
    Odd (∑ q ∈ N.primeFactors, N / q) ↔ Odd N.primeFactors.card := by
  have hfilter : N.primeFactors.filter (fun q => Odd (N / q)) = N.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
    exact (Nat.odd_mul.mp hoddmul).2
  have h := Finset.odd_sum_iff_odd_card_odd (s := N.primeFactors) (f := fun q => N / q)
  simpa [hfilter] using h
-- simp.AI include end: odd_sum_div_odd_iff_card
theorem card_ge_eighteen_of_deriv_two_mul_sub_four (M : ℕ) (hsq : Squarefree M)
    (hodd : Odd M) (hcard2 : 2 ≤ M.primeFactors.card)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    18 ≤ M.primeFactors.card := by
  by_contra hle
  have hlt : M.primeFactors.card < 18 := not_le.mp hle
  have hM2 : 2 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0, Nat.primeFactors_zero, Finset.card_empty] at hcard2
      omega
    · have h1 : M ≠ 1 := by
        intro h1
        rw [h1, Nat.primeFactors_one, Finset.card_empty] at hcard2
        omega
      omega
  have hEvenSum : Even (∑ q ∈ M.primeFactors, M / q) := by
    rw [h]
    exact ⟨M - 2, by omega⟩
  have hnc : ¬ Odd M.primeFactors.card := by
    intro hc
    have hso : Odd (∑ q ∈ M.primeFactors, M / q) :=
      (odd_sum_div_odd_iff_card M hodd).mpr hc
    obtain ⟨k, hk⟩ := hso
    obtain ⟨j, hj⟩ := hEvenSum
    omega
  have hmod : M.primeFactors.card % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one M.primeFactors.card with h' | h'
    · exact h'
    · exfalso
      exact hnc ⟨M.primeFactors.card / 2, by omega⟩
  have hEven : Even M.primeFactors.card := by
    refine ⟨M.primeFactors.card / 2, ?_⟩
    have hdm := Nat.div_add_mod M.primeFactors.card 2
    omega
  obtain ⟨r, hr⟩ := hEven
  exact not_deriv_two_mul_sub_four_card_le_sixteen M hsq hodd hcard2 (by omega) h
-- simp.AI include end: card_ge_eighteen_of_deriv_two_mul_sub_four

-- simp.AI include begin: even_card_of_odd_deriv_two_mul_sub_four sha256=73d9b56b6120eb7fe060f582456579c10378a5b9a379891893905d1ac037a37c
-- assembly

-- simp.AI include begin: odd_sum_div_odd_iff_card sha256=6f73e33a36ad96d2a3a50840c1b8452ad31f362b77a49ed1862889144d75750e
theorem even_card_of_odd_deriv_two_mul_sub_four (M : ℕ) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : Even M.primeFactors.card := by
  have hD : ¬ Odd (∑ q ∈ M.primeFactors, M / q) := by
    rw [h]
    rintro ⟨k, hk⟩
    omega
  have hiff : Odd (∑ q ∈ M.primeFactors, M / q) ↔ Odd M.primeFactors.card :=
    odd_sum_div_odd_iff_card M hodd
  have hnot : ¬ Odd M.primeFactors.card := fun hc => hD (hiff.mpr hc)
  exact Nat.not_odd_iff_even.mp hnot
-- simp.AI include end: even_card_of_odd_deriv_two_mul_sub_four

-- simp.AI include begin: no_odd_squarefree_deriv_two_mul_sub_four_card_even_small_modfour sha256=fc15e233596da93278d217a2cfb1898c000aceddc2d5c050b0b26629b001bc3a
-- assembly

-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
theorem nth_odd_prime_values_15_17 :
    Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 15 = 59 ∧
    Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 16 = 61 ∧
    Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 17 = 67 := by
  refine ⟨?_, ?_, ?_⟩ <;> exact nth_of_count _ _ _ (by norm_num) (by decide)

theorem sum_inv_odd_prime_card_le_eighteen (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card = 18) :
    ∑ p ∈ T, (p : ℚ)⁻¹ < 3 / 2 := by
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
  have h3 : ∑ i ∈ Finset.range 18,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 3 / 2 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    obtain ⟨v15, v16, v17⟩ := nth_odd_prime_values_15_17
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [v17, v16, v15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  rw [hcard] at h1
  linarith

theorem no_odd_squarefree_deriv_two_mul_sub_four_card_even_small_modfour (M : ℕ)
    (hsq : Squarefree M) (hodd : Odd M) (hcard : M.primeFactors.card = 18)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : False := by
  have hM2 : 2 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0, Nat.primeFactors_zero, Finset.card_empty] at hcard
      omega
    · have h1 : M ≠ 1 := by
        intro h1
        rw [h1, Nat.primeFactors_one, Finset.card_empty] at hcard
        omega
      omega
  have hinv := inv_sum_eq_div M hM2 hsq
  rw [h] at hinv
  have hT : ∀ p ∈ M.primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have h2 : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hp2
    subst hp2
    have hd : 2 ∣ M := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨j, hj⟩ := hd
    omega
  have hup := sum_inv_odd_prime_card_le_eighteen M.primeFactors hT h2 hcard
  have hlt : ((2 * M - 4 : ℕ) : ℚ) / M < 3 / 2 := by
    rw [← hinv]
    exact hup
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have h0 : (0 : ℕ) < M := by omega
    exact_mod_cast h0
  have hM8 : (M : ℚ) < 8 := by
    have hsub : ((2 * M - 4 : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
      have h4 : 4 ≤ 2 * M := by omega
      rw [Nat.cast_sub h4]
      push_cast
      ring
    rw [hsub] at hlt
    have hmul : 2 * (2 * (M : ℚ) - 4) < 3 * (M : ℚ) := by
      have h3 := (div_lt_iff₀ hMpos).mp hlt
      linarith
    linarith
  have hMlt8 : M < 8 := by exact_mod_cast hM8
  have hsub : M.primeFactors ⊆ ({3, 5, 7} : Finset ℕ) := by
    intro p hp
    have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hMne : M ≠ 0 := by omega
    have hple : p ≤ M := Nat.le_of_dvd (by omega) hpM
    have hne2 := h2 p hp
    have hp7 : p ≤ 7 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases p
    · norm_num at hpprime
    · norm_num at hpprime
    · exact absurd rfl hne2
    · decide
    · norm_num at hpprime
    · decide
    · norm_num at hpprime
    · decide
  have hc := Finset.card_le_card hsub
  have h3 : ({3, 5, 7} : Finset ℕ).card = 3 := by decide
  omega
-- simp.AI include end: no_odd_squarefree_deriv_two_mul_sub_four_card_even_small_modfour
theorem card_ge_twenty_of_deriv_two_mul_sub_four (M : ℕ) (hsq : Squarefree M) (hodd : Odd M)
    (hcard2 : 2 ≤ M.primeFactors.card)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : 20 ≤ M.primeFactors.card := by
  have h18 : 18 ≤ M.primeFactors.card :=
    card_ge_eighteen_of_deriv_two_mul_sub_four M hsq hodd hcard2 h
  have heven : Even M.primeFactors.card :=
    even_card_of_odd_deriv_two_mul_sub_four M hodd h
  have hne : M.primeFactors.card ≠ 18 := fun hc =>
    no_odd_squarefree_deriv_two_mul_sub_four_card_even_small_modfour M hsq hodd hc h
  obtain ⟨k, hk⟩ := heven
  omega
-- simp.AI include end: card_ge_twenty_of_deriv_two_mul_sub_four

-- simp.AI include begin: giuga_least_prime_power_bound sha256=5fd8f9e9cbc0176f982b013c01bc4d2b56cac4a0776fc1c09a06c075936d240b
theorem pow_card_le_prod_aux (s : Finset ℕ) (a : ℕ) (hs : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, pow_succ']
      have hxle : a ≤ x := hs x (Finset.mem_insert_self x s)
      have hs' : ∀ y ∈ s, a ≤ y := fun y hy => hs y (Finset.mem_insert_of_mem hy)
      calc a * a ^ s.card = a * a ^ s.card := rfl
        _ ≤ x * ∏ y ∈ s, y := Nat.mul_le_mul hxle (ih hs')

theorem giuga_least_prime_power_bound (M p : ℕ) (hsq : Squarefree M)
    (hp : p ∈ M.primeFactors) (hpmin : ∀ q ∈ M.primeFactors, p ≤ q) :
    p ^ (M.primeFactors.card - 1) ≤ M / p := by
  have hprod : ∏ q ∈ M.primeFactors, q = M := Nat.prod_primeFactors_of_squarefree hsq
  have hsplit : M = p * ∏ q ∈ M.primeFactors.erase p, q := by
    conv_lhs => rw [← hprod]
    exact (Finset.mul_prod_erase M.primeFactors id hp).symm
  have hp0 : 0 < p := Nat.pos_of_mem_primeFactors hp
  have hdiv : M / p = ∏ q ∈ M.primeFactors.erase p, q := by
    conv_lhs => rw [hsplit]
    exact Nat.mul_div_cancel_left _ hp0
  have hcard : (M.primeFactors.erase p).card = M.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hp
  have hbound : p ^ (M.primeFactors.erase p).card ≤ ∏ q ∈ M.primeFactors.erase p, q :=
    pow_card_le_prod_aux (M.primeFactors.erase p) p
      (fun q hq => hpmin q (Finset.mem_of_mem_erase hq))
  rw [hcard] at hbound
  rw [hdiv]
  exact hbound
-- simp.AI include end: giuga_least_prime_power_bound

theorem giuga_branch_least_prime_nineteen_power (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hodd : Odd M) (hp : p ∈ M.primeFactors) (hpmin : ∀ q ∈ M.primeFactors, p ≤ q)
    (hcard2 : 2 ≤ M.primeFactors.card)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : p ^ 19 ≤ M / p := by
  have hcard : 20 ≤ M.primeFactors.card :=
    card_ge_twenty_of_deriv_two_mul_sub_four M hsq hodd hcard2 h
  have hb : p ^ (M.primeFactors.card - 1) ≤ M / p :=
    giuga_least_prime_power_bound M p hsq hp hpmin
  have hle : 19 ≤ M.primeFactors.card - 1 := by omega
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'
  calc p ^ 19 ≤ p ^ (M.primeFactors.card - 1) := Nat.pow_le_pow_right hp1 hle
    _ ≤ M / p := hb
-- simp.AI include end: giuga_branch_least_prime_nineteen_power

-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
theorem giuga_prime_dvd_cofactor_plus_four (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hp : p ∈ M.primeFactors)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    p ∣ (M / p + 4) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hMxp : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
  set T := ∑ q ∈ M.primeFactors.erase p, M / q with hTdef
  have hsplit : M / p + T = 2 * M - 4 := by
    rw [hTdef]
    rw [Finset.add_sum_erase M.primeFactors (fun q => M / q) hp]
    exact h
  have hT_dvd : p ∣ T := by
    rw [hTdef]
    apply Finset.dvd_sum
    intro q hq
    have hqmem : q ∈ M.primeFactors := Finset.mem_of_mem_erase hq
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hqmem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hqmem).2.1
    have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hcop : Nat.Coprime q p := (Nat.coprime_primes hq_prime hp_prime).mpr hqne
    have hqX : q ∣ M / p := by
      have hmul : q ∣ p * (M / p) := by rw [hMxp]; exact hq_dvd
      exact hcop.dvd_of_dvd_mul_left hmul
    refine ⟨(M / p) / q, ?_⟩
    conv_lhs => rw [← hMxp]
    exact Nat.mul_div_assoc p hqX
  have hp_2M : p ∣ 2 * M := by
    obtain ⟨k, hk⟩ := hp_dvd
    exact ⟨2 * k, by rw [hk]; ring⟩
  have hsub : p ∣ (2 * M - T) := Nat.dvd_sub hp_2M hT_dvd
  have h4 : 2 * M - 4 + 4 = 2 * M := Nat.sub_add_cancel (show 4 ≤ 2 * M by omega)
  have haT : (M / p + 4) + T = 2 * M := by
    calc (M / p + 4) + T = (M / p + T) + 4 := by ring
      _ = (2 * M - 4) + 4 := by rw [hsplit]
      _ = 2 * M := h4
  have heq2 : M / p + 4 = 2 * M - T := by
    rw [← haT, Nat.add_sub_cancel_right]
  rw [heq2]
  exact hsub
-- simp.AI include end: giuga_prime_dvd_cofactor_plus_four

-- simp.AI include begin: giuga_squeeze_conjunction_false sha256=a7a24cbfdcac3c1ced0347b3b1432948d8d8c1cdc7ae83ee0a62df956fb2054b
-- Giuga squeeze conjunction is false: third conjunct contradicts not_pow18_le_four_r_add_one

-- simp.AI include begin: not_pow18_le_four_r_add_one sha256=a7f8f92672f6f9a63e3e0c2c5f8267cb6c5a65ca3a081b8762955ee391b67a2a
theorem not_pow18_le_four_r_add_one (r : ℕ) (hr : 3 ≤ r) : ¬ (r ^ 18 ≤ 4 * r + 1) := by
  intro h
  have h3 : 4 * r + 1 < r ^ 3 := by nlinarith [sq_nonneg (r : ℤ), hr]
  have h15 : 1 ≤ r ^ 15 := Nat.one_le_pow 15 r (by omega)
  have hpow : r ^ 18 = r ^ 3 * r ^ 15 := by
    rw [show (18 : ℕ) = 3 + 15 by norm_num, pow_add]
  nlinarith [hpow, h3, h15]
-- simp.AI include end: not_pow18_le_four_r_add_one

theorem giuga_squeeze_conjunction_false (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors) (hrmin : ∀ q ∈ M.primeFactors, r ≤ q) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : ¬ (r ^ 19 ≤ M / r ∧ r ∣ M / r + 4 ∧ r ^ 18 ≤ 4 * r + 1) := by
  rintro ⟨-, -, h3⟩
  have hpr : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hr2 : 2 ≤ r := hpr.two_le
  have hdvd : r ∣ M := (Nat.mem_primeFactors.mp hr).2.1
  have hne2 : r ≠ 2 := by
    intro h
    subst h
    obtain ⟨j, hj⟩ := hdvd
    obtain ⟨k, hk⟩ := hodd
    omega
  exact not_pow18_le_four_r_add_one r (by omega) h3
-- simp.AI include end: giuga_squeeze_conjunction_false
set_option maxHeartbeats 800000 in
theorem giuga_third_conjunct_false (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors)
    (hrmin : ∀ q ∈ M.primeFactors, r ≤ q)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    ¬ (r ^ 18 ≤ 4 * r + 1) := by
  intro h3
  have h1 : r ^ 19 ≤ M / r :=
    giuga_branch_least_prime_nineteen_power M r hM hsq hodd hr hrmin (by omega) hderiv
  have h2 : r ∣ M / r + 4 :=
    giuga_prime_dvd_cofactor_plus_four M r hM hsq hr hderiv
  exact giuga_squeeze_conjunction_false M r hM hsq hodd hcard hr hrmin hderiv ⟨h1, h2, h3⟩
