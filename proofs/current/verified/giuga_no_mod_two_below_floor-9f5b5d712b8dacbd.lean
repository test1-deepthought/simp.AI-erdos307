import Mathlib

-- simp.AI include begin: giuga_branch_no_small_modulus_twentyeight sha256=77a17f4d64750a78b5d4f8218f16de5227fdfc9ab3608ec64bb778b99bd85042
-- simp.AI include begin: card_ge_twenty_eight_of_deriv_two_mul_sub_four sha256=11e57f42c5fdf91dfcfed8d81fecd3c7a8d9d52442630010e472a5ca822261c5
-- simp.AI include begin: even_card_of_odd_deriv_two_mul_sub_four sha256=73d9b56b6120eb7fe060f582456579c10378a5b9a379891893905d1ac037a37c
-- assembly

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

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree

-- simp.AI include begin: pow_card_le_prod_aux sha256=65b525561560a5caba025fe17b72b28672e50b477b3f778659ea15989b528048
theorem pow_card_le_prod_aux (s : Finset ℕ) (a : ℕ) (hs : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, pow_succ']
      have hxle : a ≤ x := hs x (Finset.mem_insert_self x s)
      have hs' : ∀ y ∈ s, a ≤ y := fun y hy => hs y (Finset.mem_insert_of_mem hy)
      calc a * a ^ s.card ≤ x * ∏ y ∈ s, y := Nat.mul_le_mul hxle (ih hs')
-- simp.AI include end: pow_card_le_prod_aux

-- simp.AI include begin: sum_inv_odd_prime_twentysix_lt sha256=5b235ff41701494dd6e0b55c91a17932712a136761ff369fb322e493c4f1ea72
theorem nth_of_count (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

-- simp.AI include begin: sum_inv_odd_prime_envelope sha256=146023e02d2c68d4ef2674de6fbc8069f050ca53dc3f20767ddd475ea4bee525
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

theorem sum_inv_odd_prime_envelope (K : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card ≤ K) :
    ∑ p ∈ T, (p : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hT' : ∀ p ∈ T, (Nat.Prime p ∧ p ≠ 2) := fun p hp => ⟨hT p hp, h2 p hp⟩
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos T.card T rfl hT'
  have h2le : ∑ i ∈ Finset.range T.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range K,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  linarith
-- simp.AI include end: sum_inv_odd_prime_envelope

set_option maxRecDepth 100000

theorem sum_inv_odd_prime_twentysix_lt (T : Finset ℕ)
    (hT : ∀ p ∈ T, Nat.Prime p) (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card ≤ 26) :
    ∑ p ∈ T, (p : ℚ)⁻¹ < 4 / 3 := by
  have hb := sum_inv_odd_prime_envelope 26 T hT h2 hcard
  have e0 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 0 = 3 :=
    nth_of_count _ 0 3 (by norm_num) (by decide)
  have e1 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1 = 5 :=
    nth_of_count _ 1 5 (by norm_num) (by decide)
  have e2 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 2 = 7 :=
    nth_of_count _ 2 7 (by norm_num) (by decide)
  have e3 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 3 = 11 :=
    nth_of_count _ 3 11 (by norm_num) (by decide)
  have e4 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 4 = 13 :=
    nth_of_count _ 4 13 (by norm_num) (by decide)
  have e5 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 5 = 17 :=
    nth_of_count _ 5 17 (by norm_num) (by decide)
  have e6 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 6 = 19 :=
    nth_of_count _ 6 19 (by norm_num) (by decide)
  have e7 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 7 = 23 :=
    nth_of_count _ 7 23 (by norm_num) (by decide)
  have e8 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 8 = 29 :=
    nth_of_count _ 8 29 (by norm_num) (by decide)
  have e9 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 9 = 31 :=
    nth_of_count _ 9 31 (by norm_num) (by decide)
  have e10 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 10 = 37 :=
    nth_of_count _ 10 37 (by norm_num) (by decide)
  have e11 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11 = 41 :=
    nth_of_count _ 11 41 (by norm_num) (by decide)
  have e12 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 12 = 43 :=
    nth_of_count _ 12 43 (by norm_num) (by decide)
  have e13 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 13 = 47 :=
    nth_of_count _ 13 47 (by norm_num) (by decide)
  have e14 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 14 = 53 :=
    nth_of_count _ 14 53 (by norm_num) (by decide)
  have e15 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 15 = 59 :=
    nth_of_count _ 15 59 (by norm_num) (by decide)
  have e16 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 16 = 61 :=
    nth_of_count _ 16 61 (by norm_num) (by decide)
  have e17 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 17 = 67 :=
    nth_of_count _ 17 67 (by norm_num) (by decide)
  have e18 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 18 = 71 :=
    nth_of_count _ 18 71 (by norm_num) (by decide)
  have e19 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 19 = 73 :=
    nth_of_count _ 19 73 (by norm_num) (by decide)
  have e20 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 20 = 79 :=
    nth_of_count _ 20 79 (by norm_num) (by decide)
  have e21 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 21 = 83 :=
    nth_of_count _ 21 83 (by norm_num) (by decide)
  have e22 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 22 = 89 :=
    nth_of_count _ 22 89 (by norm_num) (by decide)
  have e23 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 23 = 97 :=
    nth_of_count _ 23 97 (by norm_num) (by decide)
  have e24 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 24 = 101 :=
    nth_of_count _ 24 101 (by norm_num) (by decide)
  have e25 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 25 = 103 :=
    nth_of_count _ 25 103 (by norm_num) (by decide)
  have hval : (∑ i ∈ Finset.range 26,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) < 4 / 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15, e14, e13, e12, e11, e10,
        e9, e8, e7, e6, e5, e4, e3, e2, e1, e0]
    norm_num
  linarith
-- simp.AI include end: sum_inv_odd_prime_twentysix_lt

theorem card_ge_twenty_eight_of_deriv_two_mul_sub_four (M : ℕ) (hM : 2 ≤ M)
    (hsq : Squarefree M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    28 ≤ M.primeFactors.card := by
  have heven : Even M.primeFactors.card :=
    even_card_of_odd_deriv_two_mul_sub_four M hodd h
  have h3 : ∀ x ∈ M.primeFactors, 3 ≤ x := by
    intro x hx
    have hxp : Nat.Prime x := Nat.prime_of_mem_primeFactors hx
    have hx2 : x ≠ 2 := by
      intro hxe
      subst hxe
      have hd : 2 ∣ M := Nat.dvd_of_mem_primeFactors hx
      obtain ⟨j, hj⟩ := hodd
      obtain ⟨i, hi⟩ := hd
      omega
    have h2le : 2 ≤ x := hxp.two_le
    omega
  have hne : M.primeFactors.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hp := prod_primeFactors_squarefree M hsq
    rw [hcon] at hp
    simp at hp
    omega
  have hcard1 : 0 < M.primeFactors.card := Finset.card_pos.mpr hne
  have hcard2 : 2 ≤ M.primeFactors.card := by
    obtain ⟨k, hk⟩ := heven
    omega
  have hM9 : 9 ≤ M := by
    have hpow : 3 ^ M.primeFactors.card ≤ ∏ x ∈ M.primeFactors, x :=
      pow_card_le_prod_aux M.primeFactors 3 h3
    rw [← prod_primeFactors_squarefree M hsq] at hpow
    have h32 : 3 ^ 2 ≤ 3 ^ M.primeFactors.card :=
      Nat.pow_le_pow_right (by norm_num) hcard2
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ M.primeFactors.card := h32
      _ ≤ M := hpow
  have hsum : (∑ q ∈ M.primeFactors, (q : ℚ)⁻¹) = 2 - 4 / (M : ℚ) := by
    rw [inv_sum_eq_div M hM hsq, h]
    have h4 : 4 ≤ 2 * M := by omega
    have hcast : ((2 * M - 4 : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
      rw [Nat.cast_sub h4]
      push_cast
      ring
    rw [hcast]
    have hMq : (M : ℚ) ≠ 0 := by
      have : (0 : ℕ) < M := by omega
      exact_mod_cast (ne_of_gt this)
    field_simp
  by_contra hlt
  rw [not_le] at hlt
  have hcardle : M.primeFactors.card ≤ 26 := by
    obtain ⟨k, hk⟩ := heven
    omega
  have hval : (∑ q ∈ M.primeFactors, (q : ℚ)⁻¹) < 4 / 3 :=
    sum_inv_odd_prime_twentysix_lt M.primeFactors
      (fun x hx => Nat.prime_of_mem_primeFactors hx)
      (fun x hx hx2 => by have := h3 x hx; omega)
      hcardle
  have hlow : (4 : ℚ) / 3 ≤ 2 - 4 / (M : ℚ) := by
    have hM6 : (6 : ℚ) ≤ (M : ℚ) := by
      have : (6 : ℕ) ≤ M := le_trans (by norm_num) hM9
      exact_mod_cast this
    have hpos : (0 : ℚ) < (M : ℚ) := by
      have : (0 : ℕ) < M := by omega
      exact_mod_cast this
    have h43 : (4 : ℚ) / (M : ℚ) ≤ 2 / 3 := by
      rw [div_le_iff₀ hpos]
      linarith
    linarith
  linarith [hsum, hval, hlow]
-- simp.AI include end: card_ge_twenty_eight_of_deriv_two_mul_sub_four

-- simp.AI include begin: giuga_branch_mod_two_modulus_lower_bound sha256=8c40aa76505b55c9d9b59e990112d31431126afcb18a1db3f5b46549b8f1da59
-- simp.AI include begin: giuga_branch_mod_two_forces_sub_two sha256=c2c5fd3820239586db0e0b610f0dc21a1f8ae53a16ed2975c44f4895288c5d8d
theorem giuga_branch_mod_two_forces_sub_two
    (M q : ℕ) (hq : Nat.Prime q) (hq2 : Nat.Prime (M - 2)) (hmod : M % q = 2) :
    q = M - 2 := by
  have hqpos : 0 < q := hq.pos
  have hlt : M % q < q := Nat.mod_lt M hqpos
  rw [hmod] at hlt
  have hdecomp : M = q * (M / q) + M % q := (Nat.div_add_mod M q).symm
  rw [hmod] at hdecomp
  have hsub : M - 2 = q * (M / q) := by omega
  have hdvd : q ∣ M - 2 := ⟨M / q, hsub⟩
  rcases (Nat.dvd_prime hq2).mp hdvd with h1 | h2
  · exact absurd h1 hq.ne_one
  · exact h2
-- simp.AI include end: giuga_branch_mod_two_forces_sub_two

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem giuga_branch_mod_two_modulus_lower_bound
    (M q : ℕ) (hsq : Squarefree M) (hnot2 : ¬ (2 ∣ M))
    (hq : Nat.Prime q) (hq2 : Nat.Prime (M - 2)) (hmod : M % q = 2) :
    3 ^ M.primeFactors.card ≤ q + 2 := by
  have hqeq : q = M - 2 := giuga_branch_mod_two_forces_sub_two M q hq hq2 hmod
  have hMge : 4 ≤ M := by
    have h2 : 2 ≤ M - 2 := hq2.two_le
    omega
  have hq2eq : q + 2 = M := by omega
  have hbound : 3 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p := by
    refine pow_card_le_prod_aux M.primeFactors 3 ?_
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hdvd
      exact hnot2 hdvd
    have htwo := hpp.two_le
    omega
  have hprod : (∏ p ∈ M.primeFactors, p) = M := (prod_primeFactors_squarefree M hsq).symm
  calc 3 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p := hbound
    _ = M := hprod
    _ = q + 2 := hq2eq.symm
-- simp.AI include end: giuga_branch_mod_two_modulus_lower_bound

theorem giuga_branch_no_small_modulus_twentyeight
    (M q : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)
    (hq : Nat.Prime q) (hq2 : Nat.Prime (M - 2)) (hmod : M % q = 2) :
    3 ^ 28 ≤ q + 2 := by
  have hcard : 28 ≤ M.primeFactors.card :=
    card_ge_twenty_eight_of_deriv_two_mul_sub_four M hM hsq hodd hderiv
  have hb : 3 ^ M.primeFactors.card ≤ q + 2 :=
    giuga_branch_mod_two_modulus_lower_bound M q hsq hodd.not_two_dvd_nat hq hq2 hmod
  have h28 : (3 : ℕ) ^ 28 ≤ 3 ^ M.primeFactors.card := by
    apply pow_le_pow_right₀ (by norm_num) hcard
  exact le_trans h28 hb
-- simp.AI include end: giuga_branch_no_small_modulus_twentyeight

theorem giuga_no_mod_two_below_floor (M q : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) (hq : Nat.Prime q) (hq2 : Nat.Prime (M - 2)) (hsmall : q + 2 < 3 ^ 28) : M % q ≠ 2 := by
  intro hmod
  have hfloor := giuga_branch_no_small_modulus_twentyeight M q hM hodd hsq hderiv hq hq2 hmod
  omega
