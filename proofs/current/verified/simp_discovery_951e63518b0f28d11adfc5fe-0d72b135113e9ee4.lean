import Mathlib

def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- simp.AI include begin: even_card_ge_two_of_card_even sha256=98c103206d4e1fe8f68c98cd2d2da2113620e12986780a2987336132bc6275b0
theorem even_card_ge_two_of_card_even (N : ℕ) (hN : 2 ≤ N) (hcard : Even N.primeFactors.card) : 2 ≤ N.primeFactors.card := by
  have hpos : 0 < N.primeFactors.card := by
    apply Finset.card_pos.mpr
    exact Nat.exists_prime_and_dvd (by omega : N ≠ 1) |> fun ⟨p, hp, hpd⟩ => ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  rcases hcard with ⟨k, hk⟩
  omega
-- simp.AI include end: even_card_ge_two_of_card_even

-- simp.AI include begin: simp_discovery_f2469cc39a70a2d41968e34f sha256=6f32278e4f10c6ee48f06392ae68d779d06732f95b3cc0bdf6309e6ab9b50bbd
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

-- simp.AI include begin: deriv_gt_self_of_card_ge_eighteen sha256=789673b3a5ed97403be73bcfdb697de7e55446294091986d54019b6e3a38e099
-- assembly

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem deriv_gt_self_of_card_ge_eighteen (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hodd : Odd M) (hcard : 18 ≤ M.primeFactors.card)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  have hcard2 : 2 ≤ M.primeFactors.card := by omega
  have hcard1 : 1 < M.primeFactors.card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard1
  have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hpdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hqdvd : q ∣ M := Nat.dvd_of_mem_primeFactors hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hpP hqP).mpr hpq
  have hpq_dvd : p * q ∣ M := hcop.mul_dvd_of_dvd_of_dvd hpdvd hqdvd
  have hge : 6 ≤ p * q := by
    have hp2 : 2 ≤ p := hpP.two_le
    have hq2 : 2 ≤ q := hqP.two_le
    have h3 : 3 ≤ p ∨ 3 ≤ q := by
      by_contra hc
      push_neg at hc
      have hp' : p = 2 := by omega
      have hq' : q = 2 := by omega
      exact hpq (by rw [hp', hq'])
    rcases h3 with h3 | h3 <;> nlinarith
  have hM4 : 4 < M := by
    have hle : p * q ≤ M := Nat.le_of_dvd (by omega) hpq_dvd
    omega
  rw [inv_sum_eq_div M hM hsq, h]
  have hsub : ((2 * M - 4 : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
    have hle : 4 ≤ 2 * M := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [hsub]
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hdiv : (2 * (M : ℚ) - 4) / (M : ℚ) = 2 - 4 / (M : ℚ) := by
    field_simp
  rw [hdiv]
  have h4' : (4 : ℚ) < (M : ℚ) := by exact_mod_cast hM4
  have hlt : (4 : ℚ) / (M : ℚ) < 1 := by
    rw [div_lt_one hMpos]
    exact h4'
  linarith
-- simp.AI include end: deriv_gt_self_of_card_ge_eighteen


set_option autoImplicit false in
theorem simp_discovery_f2469cc39a70a2d41968e34f : ∀ (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M) (hcard : 2 ≤ M.primeFactors.card) (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4), ( 1 : ℚ ) < ∑ p ∈ M.primeFactors , ( p : ℚ ) ⁻¹ := by
  have localFact0 := @card_ge_eighteen_of_deriv_two_mul_sub_four
  have localFact1 := @deriv_gt_self_of_card_ge_eighteen
  intros
  first | (solve_by_elim; done) | (simp_all; done) | (omega; done) | (linarith; done) | grind only
-- simp.AI include end: simp_discovery_f2469cc39a70a2d41968e34f


set_option autoImplicit false in
theorem simp_discovery_951e63518b0f28d11adfc5fe : ∀ (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) (hcard : Even M.primeFactors.card) (h3 : (3 : ℕ) ∈ M.primeFactors) (h5 : (5 : ℕ) ∈ M.primeFactors) (h7 : (7 : ℕ) ∈ M.primeFactors) (h11 : (11 : ℕ) ∈ M.primeFactors) (h13 : (13 : ℕ) ∈ M.primeFactors) (h17 : (17 : ℕ) ∈ M.primeFactors), ( 1 : ℚ ) < ∑ p ∈ M.primeFactors , ( p : ℚ ) ⁻¹ := by
  have localFact0 := @even_card_ge_two_of_card_even
  have localFact1 := @simp_discovery_f2469cc39a70a2d41968e34f
  intros
  first | (solve_by_elim; done) | (simp_all; done) | (omega; done) | (linarith; done) | grind only
