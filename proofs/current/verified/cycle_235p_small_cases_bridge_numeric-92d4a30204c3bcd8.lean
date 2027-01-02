import Mathlib

-- simp.AI include begin: cycle_235p_small_cases_card_ge_eighteen sha256=a01aeb5e51be72168f1d0143ff7b5845a2deb609cb0a94d38e214c4e772f4a5f
-- simp.AI include begin: cycle_235p_small_cases_card_ge_seventeen sha256=24dfadaaece11052ee27adb190a806fa96065d6c84d970592cf0e96e983e9ca6
-- simp.AI include begin: cycle_235p_least_prime_small_cases_split sha256=10cf06a69ba05e1337c1f6e68148b467d4552071cb905a2a808d8f600e8249eb
-- simp.AI include begin: coprime_30p_N_235p sha256=2b6beac0899a2a65b9741a46744b49053acceb4e52067343a2d01c81d671d87c
-- simp.AI include begin: primeFactors_235p_ge_seven sha256=982f04bf7f8924319035c29d522cdbf5af65c7bf861ca08647a5c0dfb4fce64d
theorem primeFactors_235p_ge_seven (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30) (hr : r ∈ N.primeFactors) : 7 ≤ r := by
  have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  rw [hN] at hrd
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hn2 : ¬ (2 : ℕ) ∣ 31 * p + 30 := by
    intro h
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨c, hc⟩ := h
    omega
  have hn3 : ¬ (3 : ℕ) ∣ 31 * p + 30 := by
    intro h
    have h3p : (3 : ℕ) ∣ p := by omega
    have hpe : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
    omega
  have hn5 : ¬ (5 : ℕ) ∣ 31 * p + 30 := by
    intro h
    have h5p : (5 : ℕ) ∣ p := by omega
    have hpe : p = 5 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h5p).symm
    omega
  have h2 : r ≠ 2 := fun h => hn2 (by rw [h] at hrd; exact hrd)
  have h3 : r ≠ 3 := fun h => hn3 (by rw [h] at hrd; exact hrd)
  have h5 : r ≠ 5 := fun h => hn5 (by rw [h] at hrd; exact hrd)
  have h4 : r ≠ 4 := by
    intro h
    rw [h] at hrp
    exact absurd hrp (by decide)
  have h6 : r ≠ 6 := by
    intro h
    rw [h] at hrp
    exact absurd hrp (by decide)
  have hle : 2 ≤ r := hrp.two_le
  omega
-- simp.AI include end: primeFactors_235p_ge_seven

theorem coprime_30p_N_235p (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hN : N = 31 * p + 30) :
    Nat.Coprime (30 * p) N := by
  have hprime30 : ∀ r : ℕ, Nat.Prime r → r ∣ 30 → r ≤ 5 := by
    intro r hr h
    have h30 : (30 : ℕ) = 2 * 3 * 5 := by norm_num
    rw [h30] at h
    rcases hr.dvd_mul.mp h with h' | h'
    · rcases hr.dvd_mul.mp h' with h2 | h3
      · have := (Nat.dvd_prime Nat.prime_two).mp h2
        have := hr.two_le
        omega
      · have := (Nat.dvd_prime Nat.prime_three).mp h3
        have := hr.two_le
        omega
    · have := (Nat.dvd_prime Nat.prime_five).mp h'
      have := hr.two_le
      omega
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hqP, hqd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨hq30, hqN⟩ := Nat.dvd_gcd_iff.mp hqd
  have hNne : N ≠ 0 := by omega
  have hge7 : 7 ≤ q :=
    primeFactors_235p_ge_seven p N q hp hp7 hN (Nat.mem_primeFactors.mpr ⟨hqP, hqN, hNne⟩)
  rcases hqP.dvd_mul.mp hq30 with h | h
  · have := hprime30 q hqP h
    omega
  · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hqP hp).mp h
    have hp30 : p ∣ 30 := by
      have h1 : p ∣ N := by rw [← hqp]; exact hqN
      have h2 : p ∣ 31 * p := dvd_mul_of_dvd_right dvd_rfl 31
      have h3 : p ∣ N - 31 * p := Nat.dvd_sub h1 h2
      have h4 : N - 31 * p = 30 := by omega
      rwa [h4] at h3
    have := hprime30 p hp hp30
    omega
-- simp.AI include end: coprime_30p_N_235p

-- simp.AI include begin: cycle_235p_card_ge_sixteen sha256=bcf24d34f9f430f22504ad55425143e1fbebb317dd10498e794f28837a9f0ac9
-- simp.AI include begin: cycle_235p_sum_ge sha256=07efe305aa6ab67ab4a28e6ad59ba862416b3de0f4336904e14c8a000e7329c6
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

theorem cycle_235p_sum_ge (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30)
    (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) :
    (210 : ℚ) / 247 ≤ ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
  have hN2 : 2 ≤ N := by omega
  have hS : (∑ q ∈ N.primeFactors, (q : ℚ)⁻¹) = (30 * (p : ℚ)) / (N : ℚ) := by
    rw [inv_sum_eq_div N hN2 hsq, hderiv]
    push_cast
    ring
  rw [hS]
  have hNQ : (N : ℚ) = 31 * (p : ℚ) + 30 := by
    rw [hN]
    push_cast
    ring
  rw [hNQ]
  have hp7q : (7 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp7
  have hpos : (0 : ℚ) < 31 * (p : ℚ) + 30 := by linarith
  have hdiff : (30 * (p : ℚ)) / (31 * (p : ℚ) + 30) - (210 : ℚ) / 247
      = (900 * (p : ℚ) - 6300) / (247 * (31 * (p : ℚ) + 30)) := by
    field_simp
    ring
  have hnn : (0 : ℚ) ≤ (900 * (p : ℚ) - 6300) / (247 * (31 * (p : ℚ) + 30)) := by
    apply div_nonneg
    · nlinarith
    · nlinarith
  linarith
-- simp.AI include end: cycle_235p_sum_ge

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

theorem cycle_235p_card_ge_sixteen (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hcop : Nat.Coprime (30 * p) N) (hN : N = 31 * p + 30)
    (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) :
    16 ≤ N.primeFactors.card := by
  by_contra hcon
  have hcard : N.primeFactors.card ≤ 15 := by omega
  have hge7 : ∀ q ∈ N.primeFactors, Nat.Prime q ∧ 7 ≤ q := by
    intro q hq
    have hpr := Nat.prime_of_mem_primeFactors hq
    have hNq : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hnot : ¬ q ∣ 30 * p := by
      intro h30
      have hg : q ∣ Nat.gcd (30 * p) N := Nat.dvd_gcd h30 hNq
      rw [hcop.gcd_eq_one] at hg
      have hle1 : q ≤ 1 := Nat.le_of_dvd (by norm_num) hg
      have h2le := hpr.two_le
      omega
    refine ⟨hpr, ?_⟩
    by_contra hlt7
    have hlt : q < 7 := by omega
    have hq2 := hpr.two_le
    interval_cases q
    · exact hnot (dvd_mul_of_dvd_left (by norm_num : (2 : ℕ) ∣ 30) p)
    · exact hnot (dvd_mul_of_dvd_left (by norm_num : (3 : ℕ) ∣ 30) p)
    · norm_num at hpr
    · exact hnot (dvd_mul_of_dvd_left (by norm_num : (5 : ℕ) ∣ 30) p)
    · norm_num at hpr
  have hle := sum_inv_le_of_card_le_fifteen_seven N.primeFactors hge7 hcard
  have hge := cycle_235p_sum_ge p N hp hp7 hsq hN hderiv
  linarith
-- simp.AI include end: cycle_235p_card_ge_sixteen

-- simp.AI include begin: cycle_235p_least_prime_candidates_low_card16 sha256=6657a561d1677a6eb689320e5c18bcc3351a3b87bea1220f5a9f13fc252a8e4b
-- simp.AI include begin: cycle_235p_card_bound_all sha256=a2d21a80fb602641772815882ca57e0e6dbbe6b6ea9900017e4dadefa242100b
theorem cycle_235p_card_bound_all (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    N.primeFactors.card * (30 * p - N / r) ≤ 30 * p * (N.primeFactors.card - 1) := by
  have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  have hle : ∀ q ∈ N.primeFactors, 30 * p - N / r ≤ 30 * p - N / q := by
    intro q hq
    have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
    have hqr : N / q ≤ N / r := Nat.div_le_div_left (hrmin q hq) hrpos
    have hN2 : N / 2 ≤ 30 * p := by
      have hlt : N < (30 * p + 1) * 2 := by omega
      have h1 : N / 2 < 30 * p + 1 := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr hlt
      omega
    have hqN : N / q ≤ 30 * p := by
      have : N / q ≤ N / 2 := Nat.div_le_div_left (by omega : 2 ≤ q) (by norm_num)
      omega
    omega
  have h1 : N.primeFactors.card * (30 * p - N / r)
      = ∑ q ∈ N.primeFactors, (30 * p - N / r) := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [h1]
  have hsum : ∑ q ∈ N.primeFactors, (30 * p - N / q) = 30 * p * (N.primeFactors.card - 1) := by
    have hcard : 1 ≤ N.primeFactors.card := Finset.one_le_card.mpr ⟨r, hr⟩
    have hle2 : ∀ q ∈ N.primeFactors, N / q ≤ 30 * p := by
      intro q hq
      have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
      have hN2 : N / 2 ≤ 30 * p := by
        have hlt : N < (30 * p + 1) * 2 := by omega
        have h1 : N / 2 < 30 * p + 1 := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr hlt
        omega
      have : N / q ≤ N / 2 := Nat.div_le_div_left (by omega : 2 ≤ q) (by norm_num)
      omega
    have hsub : ∑ q ∈ N.primeFactors, (30 * p - N / q)
        = ∑ q ∈ N.primeFactors, (30 * p) - ∑ q ∈ N.primeFactors, N / q := by
      rw [Finset.sum_tsub_distrib]
      intro q hq
      exact hle2 q hq
    rw [hsub, hderiv]
    rw [Finset.sum_const, smul_eq_mul]
    have hc : (N.primeFactors.card : ℕ) * (30 * p) = 30 * p * N.primeFactors.card := by ring
    rw [hc, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [← hsum]
  exact Finset.sum_le_sum hle
-- simp.AI include end: cycle_235p_card_bound_all

-- simp.AI include begin: cycle_235p_p_floor_verified sha256=322e9abccfa57987fc1a8ea1dd7542067ef57fd219225fc10d63a033c6085fed
-- simp.AI include begin: cycle_235p_seven_pow_sixteen_le sha256=34eceadd43b7fb3fc6c4ede3842504e134828a2d8ee17dbd05ad2bc6eeb9600f
-- simp.AI include begin: primeFactors_235p_ge_seven sha256=982f04bf7f8924319035c29d522cdbf5af65c7bf861ca08647a5c0dfb4fce64d
theorem cycle_235p_seven_pow_sixteen_le (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30) (hcard : 16 ≤ N.primeFactors.card) :
    7 ^ 16 ≤ N := by
  have hprod : ∏ q ∈ N.primeFactors, q = N := Nat.prod_primeFactors_of_squarefree hsq
  have hge : ∀ q ∈ N.primeFactors, 7 ≤ q := fun q hq =>
    primeFactors_235p_ge_seven p N q hp hp7 hN hq
  have h1 : (7 : ℕ) ^ N.primeFactors.card ≤ ∏ q ∈ N.primeFactors, q := by
    have hstep : ∏ q ∈ N.primeFactors, (7 : ℕ) ≤ ∏ q ∈ N.primeFactors, q :=
      Finset.prod_le_prod' (fun q hq => hge q hq)
    simpa [Finset.prod_const] using hstep
  calc (7 : ℕ) ^ 16 ≤ (7 : ℕ) ^ N.primeFactors.card :=
        Nat.pow_le_pow_right (by norm_num) hcard
    _ ≤ ∏ q ∈ N.primeFactors, q := h1
    _ = N := hprod
-- simp.AI include end: cycle_235p_seven_pow_sixteen_le

theorem cycle_235p_p_floor_verified (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30) (hcard : 16 ≤ N.primeFactors.card) :
    1072030018374 ≤ p := by
  have h := cycle_235p_seven_pow_sixteen_le p N hp hp7 hsq hN hcard
  have h2 : (7 : ℕ) ^ 16 = 33232930569601 := by norm_num
  omega
-- simp.AI include end: cycle_235p_p_floor_verified

-- simp.AI include begin: cycle_235p_least_prime_upper_16_card16 sha256=b1004bcbf527c800da5725f85a98bed0d90120d8f91b90dadad50b15986c76b8
-- simp.AI include begin: cycle_235p_card_bound_all sha256=a2d21a80fb602641772815882ca57e0e6dbbe6b6ea9900017e4dadefa242100b
theorem cycle_235p_least_prime_upper_16_card16 (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hcard : N.primeFactors.card = 16) (hpfloor : 1072030018374 ≤ p) : r ≤ 16 := by
  have hbound := cycle_235p_card_bound_all p N r hp hp7 hsq hN hderiv hr hrmin
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr2 : 2 ≤ r := hrprime.two_le
  have hmle : N / r ≤ 30 * p := by
    have hqr : N / r ≤ N / 2 := Nat.div_le_div_left hr2 (by norm_num)
    have hN2 : N / 2 ≤ 30 * p := by
      have hlt : N < (30 * p + 1) * 2 := by
        rw [hN]
        omega
      have h1 : N / 2 < 30 * p + 1 :=
        (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr hlt
      omega
    omega
  have hb : 16 * (30 * p - N / r) ≤ 30 * p * 15 := by
    simpa [hcard] using hbound
  have h30 : 30 * p ≤ 16 * (N / r) := by
    omega
  have hrdiv : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have hmul : r * (N / r) = N := Nat.mul_div_cancel' hrdiv
  have h30r : 30 * p * r ≤ 16 * N := by
    calc
      30 * p * r ≤ (16 * (N / r)) * r := Nat.mul_le_mul_right r h30
      _ = 16 * (r * (N / r)) := by ring
      _ = 16 * N := by rw [hmul]
  have hNconst : 16 * N = 496 * p + 480 := by
    rw [hN]
    ring
  have hineq : 30 * p * r ≤ 496 * p + 480 := by
    simpa [hNconst] using h30r
  by_contra hnot
  have hr17 : 17 ≤ r := by omega
  have h510 : 510 * p ≤ 30 * p * r := by
    calc
      510 * p = 30 * p * 17 := by ring
      _ ≤ 30 * p * r := Nat.mul_le_mul_left (30 * p) hr17
  have hp34 : p ≤ 34 := by
    omega
  have hpbig := cycle_235p_p_floor_verified p N hp hp7 hsq hN (by omega : 16 ≤ N.primeFactors.card)
  omega
-- simp.AI include end: cycle_235p_least_prime_upper_16_card16

-- simp.AI include begin: cycle_235p_least_prime_candidates_card sha256=89fa6264e05c5b8097bcae3f0483e0c73c85f51e211d80d4d5b2cf41cac3e947
-- candidate list with hcard

-- simp.AI include begin: cycle_235p_least_prime_finite sha256=8694f89de3d66cfc699bf096a2947c908fd148247a0afe80b5ee18139abd7d75
-- finite least-prime candidate list for the 31p+30 family

-- simp.AI include begin: cycle_235p_least_prime_upper sha256=e51dee75e93a27ec89edf7725ef365c47f1fd5b592eb1be2856fc51b45ebd0a1
theorem weighted_defect_identity2 (N a : ℕ) :
    (∑ q ∈ N.primeFactors, ((q : ℤ) - (a : ℤ)) * ((N / q : ℕ) : ℤ))
      = (N.primeFactors.card : ℤ) * (N : ℤ)
        - (a : ℤ) * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) := by
  have h1 : ∀ q ∈ N.primeFactors,
      ((q : ℤ) - (a : ℤ)) * ((N / q : ℕ) : ℤ)
        = (q : ℤ) * ((N / q : ℕ) : ℤ) - (a : ℤ) * ((N / q : ℕ) : ℤ) := by
    intro q hq
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  have h2 : ∀ q ∈ N.primeFactors, (q : ℤ) * ((N / q : ℕ) : ℤ) = (N : ℤ) := by
    intro q hq
    have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [Finset.sum_congr rfl h2, Finset.sum_const]
  simp

theorem defect_nonneg2 (N r : ℕ) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (r : ℤ) * (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ))
      ≤ (N.primeFactors.card : ℤ) * (N : ℤ) := by
  have hnonneg : 0 ≤ ∑ q ∈ N.primeFactors, ((q : ℤ) - (r : ℤ)) * ((N / q : ℕ) : ℤ) := by
    apply Finset.sum_nonneg
    intro q hq
    have h1 : (r : ℤ) ≤ (q : ℤ) := by exact_mod_cast hrmin q hq
    have h2 : (0 : ℤ) ≤ ((N / q : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le (N / q)
    exact mul_nonneg (by linarith) h2
  have hid := weighted_defect_identity2 N r
  linarith

theorem cycle_235p_least_prime_upper (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) (hr : r ∈ N.primeFactors)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hcard : N.primeFactors.card = 16) :
    r ≤ 34 := by
  have h := defect_nonneg2 N r hrmin
  have hcast : (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℤ)) = ((30 * p : ℕ) : ℤ) := by
    rw [← hderiv]
    push_cast
    rfl
  rw [hcast] at h
  have h1 : (r : ℤ) * (30 * (p : ℤ)) ≤ 16 * (31 * (p : ℤ) + 30) := by
    refine le_trans h ?_
    rw [hcard, hN]
    push_cast
    norm_num
  have hp7' : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp7
  have h2 : (0 : ℤ) < (p : ℤ) := by linarith
  nlinarith [h1, h2, hp7']
-- simp.AI include end: cycle_235p_least_prime_upper

-- simp.AI include begin: primeFactors_235p_ge_seven sha256=982f04bf7f8924319035c29d522cdbf5af65c7bf861ca08647a5c0dfb4fce64d
theorem cycle_235p_least_prime_finite (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hcard : N.primeFactors.card = 16) :
    r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 ∨ r = 31 := by
  have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have h7 : 7 ≤ r := primeFactors_235p_ge_seven p N r hp hp7 hN hr
  have h34 : r ≤ 34 :=
    cycle_235p_least_prime_upper p N r hp hp7 hsq hN hderiv hr hrmin hcard
  interval_cases r <;> first | (exfalso; exact absurd hrp (by decide)) | decide
-- simp.AI include end: cycle_235p_least_prime_finite

-- simp.AI include begin: cycle_235p_least_prime_not_dvd_31 sha256=a9c79da1946385081aaf5f1a13dc785f9a8a232a34e4b5ad11c4eadf296701d5
theorem cycle_235p_least_prime_not_dvd_31 (p N : ℕ) (hN : N = 31 * p + 30) : ¬ (31 ∣ N) := by
  intro h
  rw [hN] at h
  obtain ⟨k, hk⟩ := h
  have hge : p ≤ k := by omega
  have h30 : (31 : ℕ) ∣ 30 := ⟨k - p, by omega⟩
  omega
-- simp.AI include end: cycle_235p_least_prime_not_dvd_31
theorem cycle_235p_least_prime_candidates_card (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors)
    (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hcard : N.primeFactors.card = 16) :
    r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by
  have h := cycle_235p_least_prime_finite p N r hp hp7 hsq hN hNM hr hrmin hcard
  have hdvd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have h31 : r ≠ 31 := by
    intro h31
    rw [h31] at hdvd
    exact cycle_235p_least_prime_not_dvd_31 p N hN hdvd
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact absurd h h31
-- simp.AI include end: cycle_235p_least_prime_candidates_card
theorem cycle_235p_least_prime_candidates_low_card16 (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hcard : N.primeFactors.card = 16) : r = 7 ∨ r = 11 ∨ r = 13 := by
  have hpfloor := cycle_235p_p_floor_verified p N hp hp7 hsq hN (by omega : 16 ≤ N.primeFactors.card)
  have hle := cycle_235p_least_prime_upper_16_card16 p N r hp hp7 hsq hN hderiv hr hrmin hcard hpfloor
  have hcand := cycle_235p_least_prime_candidates_card p N r hp hp7 hsq hN hderiv hr hrmin hcard
  omega
-- simp.AI include end: cycle_235p_least_prime_candidates_low_card16

theorem cycle_235p_least_prime_small_cases_split (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hr34 : r ≤ 34) : (N.primeFactors.card = 16 ∧ (r = 7 ∨ r = 11 ∨ r = 13)) ∨ 17 ≤ N.primeFactors.card := by
  have hcop : Nat.Coprime (30 * p) N := coprime_30p_N_235p p N hp hp7 hN
  have hcard : 16 ≤ N.primeFactors.card := cycle_235p_card_ge_sixteen p N hp hp7 hsq hcop hN hderiv
  by_cases hc : N.primeFactors.card = 16
  · left
    exact ⟨hc, cycle_235p_least_prime_candidates_low_card16 p N r hp hp7 hsq hN hderiv hr hrmin hc⟩
  · right
    omega
-- simp.AI include end: cycle_235p_least_prime_small_cases_split

-- simp.AI include begin: no_cycle_235p_card16 sha256=f54cc1b9e04177f3cfe12f533fe0a80a94c3d0c882844d6369cbbb076bbe00f4
-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem nth_of_count_aux (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
theorem sum_inv_le_card_sixteen_seven (T : Finset ℕ) (hT : ∀ q ∈ T, Nat.Prime q ∧ 7 ≤ q) (hcard : T.card ≤ 16) : ∑ q ∈ T, (q : ℚ)⁻¹ < 210 / 247 := by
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
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 14 = 61 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 15 = 67) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact nth_of_count_aux _ _ _ (by norm_num) (by decide)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hv
  have hle : ∑ i ∈ Finset.range T.card, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 16, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hcard)
      (fun i _ _ => by positivity)
  have hsum : ∑ i ∈ Finset.range 16,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹ < 210 / 247 := by
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    norm_num
  linarith
-- simp.AI include end: sum_inv_le_card_sixteen_seven

theorem no_cycle_235p_card16 (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p)
    (hcard : N.primeFactors.card = 16) : False := by
  have hge := cycle_235p_sum_ge p N hp hp7 hsq hN hderiv
  have hT : ∀ q ∈ N.primeFactors, Nat.Prime q ∧ 7 ≤ q := by
    intro q hq
    exact ⟨Nat.prime_of_mem_primeFactors hq, primeFactors_235p_ge_seven p N q hp hp7 hN hq⟩
  have hle := sum_inv_le_card_sixteen_seven N.primeFactors hT (by omega)
  linarith
-- simp.AI include end: no_cycle_235p_card16

theorem cycle_235p_small_cases_card_ge_seventeen
    (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N)
    (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q)
    (hr34 : r ≤ 34) :
    17 ≤ N.primeFactors.card := by
  rcases cycle_235p_least_prime_small_cases_split p N r hp hp7 hsq hN hderiv hr hrmin hr34 with h16 | h17
  · exact absurd h16.1 (fun hcard => no_cycle_235p_card16 p N hp hp7 hsq hN hderiv hcard)
  · exact h17
-- simp.AI include end: cycle_235p_small_cases_card_ge_seventeen

-- simp.AI include begin: cycle_235p_card_even sha256=c6a9940d63de23190c27a020667c0f158dafd6f3567b3eadfc8e3d17c679c9c3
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

theorem cycle_235p_card_even (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) :
    Even N.primeFactors.card := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hNodd : Odd N := by
    rw [hN]
    obtain ⟨k, hk⟩ := hpodd
    exact ⟨31 * k + 30, by omega⟩
  have hiff := odd_sum_div_odd_iff_card N hNodd
  have hsum_even : ¬ Odd (∑ q ∈ N.primeFactors, N / q) := by
    rw [hderiv]
    rintro ⟨k, hk⟩
    omega
  have hcard_not_odd : ¬ Odd N.primeFactors.card := fun ho => hsum_even (hiff.mpr ho)
  exact Nat.not_odd_iff_even.mp hcard_not_odd
-- simp.AI include end: cycle_235p_card_even

theorem cycle_235p_small_cases_card_ge_eighteen (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hr34 : r ≤ 34) : 18 ≤ N.primeFactors.card := by
  have h17 : 17 ≤ N.primeFactors.card :=
    cycle_235p_small_cases_card_ge_seventeen p N r hp hp7 hsq hN hderiv hr hrmin hr34
  have hev : Even N.primeFactors.card :=
    cycle_235p_card_even p N hp hp7 hN hderiv
  rcases hev with ⟨m, hm⟩
  omega
-- simp.AI include end: cycle_235p_small_cases_card_ge_eighteen

-- simp.AI include begin: cycle_235p_small_cases_p_floor sha256=480e336dd69de175de9f3c2a4b085c7ba4a199dc1870fbd3a3ac8e395aaf295f
-- simp.AI include begin: cycle_235p_small_cases_card_ge_seventeen sha256=24dfadaaece11052ee27adb190a806fa96065d6c84d970592cf0e96e983e9ca6
-- simp.AI include begin: cycle_235p_least_prime_small_cases_split sha256=10cf06a69ba05e1337c1f6e68148b467d4552071cb905a2a808d8f600e8249eb
-- simp.AI include begin: coprime_30p_N_235p sha256=2b6beac0899a2a65b9741a46744b49053acceb4e52067343a2d01c81d671d87c
-- simp.AI include begin: primeFactors_235p_ge_seven sha256=982f04bf7f8924319035c29d522cdbf5af65c7bf861ca08647a5c0dfb4fce64d
def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- simp.AI include begin: cycle_235p_p_floor_verified sha256=322e9abccfa57987fc1a8ea1dd7542067ef57fd219225fc10d63a033c6085fed
-- simp.AI include begin: cycle_235p_seven_pow_sixteen_le sha256=34eceadd43b7fb3fc6c4ede3842504e134828a2d8ee17dbd05ad2bc6eeb9600f
-- simp.AI include begin: primeFactors_235p_ge_seven sha256=982f04bf7f8924319035c29d522cdbf5af65c7bf861ca08647a5c0dfb4fce64d
set_option autoImplicit false in
theorem cycle_235p_p_floor_sharp (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hcard : 16 ≤ N.primeFactors.card) (hge : ∀ q ∈ N.primeFactors, 7 ≤ q) : 1072030018374 ≤ p := by
  exact cycle_235p_p_floor_verified p N hp hp7 hsq hN hcard
-- simp.AI include end: cycle_235p_p_floor_sharp

theorem cycle_235p_small_cases_p_floor (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hr34 : r ≤ 34) : 1072030018374 ≤ p := by
  have hcard17 : 17 ≤ N.primeFactors.card :=
    cycle_235p_small_cases_card_ge_seventeen p N r hp hp7 hsq hN hderiv hr hrmin hr34
  have hcard : 16 ≤ N.primeFactors.card := by omega
  apply cycle_235p_p_floor_sharp p N hp hp7 hsq hN hcard
  intro q hq
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqdiv : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  by_contra hlt
  have hq2 : 2 ≤ q := hqprime.two_le
  have hq7 : q < 7 := by omega
  have hcases : q = 2 ∨ q = 3 ∨ q = 5 := by
    interval_cases q
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hqprime (by decide)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hqprime (by decide)
  have hle5 : q ≤ 5 := by rcases hcases with h | h | h <;> omega
  have hq30 : q ∣ 30 := by
    rcases hcases with h | h | h <;> (rw [h]; norm_num)
  have hqN : q ∣ 31 * p + 30 := by rw [← hN]; exact hqdiv
  have hq31p : q ∣ 31 * p := by
    have hsub : q ∣ (31 * p + 30) - 30 := Nat.dvd_sub hqN hq30
    simpa using hsub
  have hq31 : ¬ q ∣ 31 := by
    intro h
    have h31 : Nat.Prime 31 := by norm_num
    have heq31 : q = 31 := (Nat.prime_dvd_prime_iff_eq hqprime h31).mp h
    omega
  have hqp : q ∣ p := by
    have hd := (Nat.Prime.dvd_mul hqprime).mp hq31p
    rcases hd with h | h
    · exact absurd h hq31
    · exact h
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hqprime hp).mp hqp
  omega
-- simp.AI include end: cycle_235p_small_cases_p_floor

theorem cycle_235p_small_cases_bridge_numeric (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hr34 : r ≤ 34) : 16 ≤ N.primeFactors.card ∧ 1072030018374 ≤ p := by
  have hcard18 : 18 ≤ N.primeFactors.card :=
    cycle_235p_small_cases_card_ge_eighteen p N r hp hp7 hsq hN hderiv hr hrmin hr34
  have hpf : 1072030018374 ≤ p :=
    cycle_235p_small_cases_p_floor p N r hp hp7 hsq hN hderiv hr hrmin hr34
  exact ⟨by omega, hpf⟩
