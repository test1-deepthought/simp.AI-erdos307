import Mathlib

-- second prime cofactor size

-- simp.AI include begin: second_prime_ge_least_power_235p sha256=02699d2bea13039689acac46c81d4670f0225707deda794e4752bd8fcfe14841
-- start

-- simp.AI include begin: second_prime_power_floor_235p sha256=55bcc84700963d52babfc6cc1935a8c721f2b76d6254bae3b00870de8c3f2c36
-- placeholder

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
theorem second_prime_power_floor_235p (p N r s : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) (hr : r ∈ N.primeFactors) (hs : s ∈ N.primeFactors) (hrs : r < s) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hsmin : ∀ q ∈ N.primeFactors, s ≤ q ∨ q = r) : s ^ 14 ≤ N / (r * s) := by
  let S : Finset ℕ := N.primeFactors
  let T : Finset ℕ := (S.erase r).erase s
  have hrS : r ∈ S := hr
  have hsS : s ∈ S := hs
  have hsr : s ≠ r := by omega
  have hsmem_erase : s ∈ S.erase r := Finset.mem_erase.mpr ⟨hsr, hsS⟩
  have hnotdvd : ¬ p ∣ 30 := by
    intro hd
    have hd2 : p ∣ 2 * 15 := by simpa using hd
    rcases hp.dvd_mul.mp hd2 with h2 | h15
    · have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      omega
    · have h15' : p ∣ 3 * 5 := by simpa using h15
      rcases hp.dvd_mul.mp h15' with h3 | h5
      · have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) h3
        omega
      · have hle : p ≤ 5 := Nat.le_of_dvd (by norm_num) h5
        omega
  have hp30 : Nat.Coprime p 30 := (hp.coprime_iff_not_dvd).mpr hnotdvd
  have hpN : Nat.Coprime p N := by
    rw [hN]
    have h := (Nat.coprime_add_mul_right_right p 30 31).mpr hp30
    simpa [Nat.add_comm] using h
  have h30p : Nat.Coprime 30 p := hp30.symm
  have h30N : Nat.Coprime 30 N := by
    rw [hN]
    have h := (Nat.coprime_add_mul_right_right 30 (31 * p) 1).mpr
      ((Nat.coprime_mul_iff_right).mpr ⟨by norm_num, h30p⟩)
    exact h
  have hcop : Nat.Coprime (30 * p) N := Nat.coprime_mul_iff_left.mpr ⟨h30N, hpN⟩
  have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  have hspos : 0 < s := (Nat.prime_of_mem_primeFactors hs).pos
  have hcardS : 16 ≤ S.card := cycle_235p_card_ge_sixteen p N hp hp7 hsq hcop hN hderiv
  have hcardT : 14 ≤ T.card := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hsmem_erase, Finset.card_erase_of_mem hrS]
    omega
  have hNprod : N = ∏ q ∈ S, q := prod_primeFactors_squarefree N hsq
  have h1 : r * (∏ q ∈ S.erase r, q) = ∏ q ∈ S, q := Finset.mul_prod_erase S (fun q => q) hrS
  have h2 : s * (∏ q ∈ (S.erase r).erase s, q) = ∏ q ∈ S.erase r, q := Finset.mul_prod_erase (S.erase r) (fun q => q) hsmem_erase
  have hfac : N = (r * s) * (∏ q ∈ T, q) := by
    dsimp [T]
    calc
      N = ∏ q ∈ S, q := hNprod
      _ = r * (∏ q ∈ S.erase r, q) := h1.symm
      _ = r * (s * (∏ q ∈ (S.erase r).erase s, q)) := by rw [h2.symm]
      _ = (r * s) * (∏ q ∈ (S.erase r).erase s, q) := by ring
  have hdiv : N / (r * s) = ∏ q ∈ T, q := by
    rw [hfac]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos hrpos hspos)
  have hlow : ∀ q ∈ T, s ≤ q := by
    intro q hq
    have hqS : q ∈ S := by
      have hq1 : q ∈ S.erase r := (Finset.mem_erase.mp hq).2
      exact (Finset.mem_erase.mp hq1).2
    have hqr : q ≠ r := by
      have hq1 : q ∈ S.erase r := (Finset.mem_erase.mp hq).2
      exact (Finset.mem_erase.mp hq1).1
    rcases hsmin q hqS with h | heq
    · exact h
    · exact absurd heq hqr
  have hprodlow : (∏ q ∈ T, s) ≤ (∏ q ∈ T, q) := by
    exact Finset.prod_le_prod (fun q hq => hlow q hq)
  calc
    s ^ 14 ≤ s ^ T.card := pow_le_pow_right₀ (by omega : 1 ≤ s) hcardT
    _ = ∏ q ∈ T, s := by rw [Finset.prod_const]
    _ ≤ ∏ q ∈ T, q := hprodlow
    _ = N / (r * s) := hdiv.symm
-- simp.AI include end: second_prime_power_floor_235p

theorem second_prime_ge_least_power_235p (p N r s : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) (hr : r ∈ N.primeFactors) (hs : s ∈ N.primeFactors) (hrs : r < s) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hsmin : ∀ q ∈ N.primeFactors, s ≤ q ∨ q = r) : (r * s) * s ^ 14 ≤ N := by
  have hfloor : s ^ 14 ≤ N / (r * s) :=
    second_prime_power_floor_235p p N r s hp hp7 hsq hN hderiv hr hs hrs hrmin hsmin
  calc
    (r * s) * s ^ 14 ≤ (r * s) * (N / (r * s)) := Nat.mul_le_mul_left _ hfloor
    _ = (N / (r * s)) * (r * s) := Nat.mul_comm _ _
    _ ≤ N := Nat.div_mul_le_self N (r * s)
-- simp.AI include end: second_prime_ge_least_power_235p

-- simp.AI include begin: cofactor_congruence_235p sha256=0ac8d944f33369c482dfdc93b9f24ef9bb3094939c96f63b1e941e6f041f7a39
theorem sum_div_mod_prime_of_mem_primeFactors (M p : ℕ) (hM : Squarefree M)
    (hp : p ∈ M.primeFactors) :
    (∑ q ∈ M.primeFactors, M / q) % p = (M / p) % p := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add M.primeFactors (fun q => M / q) hp
  have hdvd : p ∣ ∑ q ∈ M.primeFactors.erase p, M / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (M / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hp_prime.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  have hsum_eq : (∑ q ∈ M.primeFactors, M / q) = M / p + p * k := by
    rw [← hsplit, hk, add_comm]
  rw [hsum_eq]
  exact Nat.add_mul_mod_self_left (M / p) p k

theorem cofactor_congruence_235p (p N q : ℕ) (hN : N = 31 * p + 30)
    (hsqN : Squarefree N) (hq : q ∈ N.primeFactors)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = 30 * p) :
    (q : ℤ) ∣ (30 * (p : ℤ) - ((N / q : ℕ) : ℤ)) := by
  have hmod : (30 * p) % q = (N / q) % q := by
    have h := sum_div_mod_prime_of_mem_primeFactors N q hsqN hq
    rwa [hNM] at h
  have hA : q * (30 * p / q) + (30 * p) % q = 30 * p := Nat.div_add_mod (30 * p) q
  have hB : q * ((N / q) / q) + (N / q) % q = N / q := Nat.div_add_mod (N / q) q
  have h1 : ((30 * p : ℕ) : ℤ)
      = (q : ℤ) * (((30 * p) / q : ℕ) : ℤ) + (((30 * p) % q : ℕ) : ℤ) := by
    have h0 := hA
    exact_mod_cast h0.symm
  have h2 : ((N / q : ℕ) : ℤ)
      = (q : ℤ) * (((N / q) / q : ℕ) : ℤ) + (((N / q) % q : ℕ) : ℤ) := by
    have h0 := hB
    exact_mod_cast h0.symm
  have hc : ((30 * p : ℕ) : ℤ) = 30 * (p : ℤ) := by push_cast; ring
  have hr : (((30 * p) % q : ℕ) : ℤ) = (((N / q) % q : ℕ) : ℤ) := by rw [hmod]
  refine ⟨(((30 * p) / q : ℕ) : ℤ) - (((N / q) / q : ℕ) : ℤ), ?_⟩
  have hd : (q : ℤ) * ((((30 * p) / q : ℕ) : ℤ) - (((N / q) / q : ℕ) : ℤ))
      = (q : ℤ) * (((30 * p) / q : ℕ) : ℤ) - (q : ℤ) * (((N / q) / q : ℕ) : ℤ) := by ring
  rw [hd]
  linarith [h1, h2, hc, hr]
-- simp.AI include end: cofactor_congruence_235p

-- simp.AI include begin: cofactor_235p_pos sha256=621757a57ec37dd9aad861625d3c65ac12199c174cf7da7fe5f8df9d16662dc8
theorem cofactor_235p_pos (p N r : ℕ) (hp7 : 7 ≤ p) (hN : N = 31 * p + 30) (hr7 : 7 ≤ r) : 0 < 30 * p - N / r := by
  have hlt : N < r * (30 * p) := by
    rw [hN]
    nlinarith
  have hdiv : N / r < 30 * p := Nat.div_lt_of_lt_mul hlt
  exact Nat.sub_pos_of_lt hdiv
-- simp.AI include end: cofactor_235p_pos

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

theorem second_prime_cofactor_size_235p (p N r s : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) (hr : r ∈ N.primeFactors) (hs : s ∈ N.primeFactors) (hrs : r < s) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hsmin : ∀ q ∈ N.primeFactors, s ≤ q ∨ q = r) : r * s ^ 14 + s ≤ 30 * p := by
  have hs7 : 7 ≤ s := primeFactors_235p_ge_seven p N s hp hp7 hN hs
  have hs_pos : 0 < s := by omega
  have hge := second_prime_ge_least_power_235p p N r s hp hp7 hsq hN hderiv hr hs hrs hrmin hsmin
  have hmul : (r * s ^ 14) * s ≤ N := by
    have : (r * s) * s ^ 14 = (r * s ^ 14) * s := by ring
    rw [this] at hge
    exact hge
  have hfloor : r * s ^ 14 ≤ N / s := (Nat.le_div_iff_mul_le hs_pos).mpr hmul
  have hpos : 0 < 30 * p - N / s := cofactor_235p_pos p N s hp7 hN hs7
  have hint := cofactor_congruence_235p p N s hN hsq hs hderiv
  have hle : N / s ≤ 30 * p := by omega
  have hcast : ((30 * p - N / s : ℕ) : ℤ) = 30 * (p : ℤ) - ((N / s : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hdivInt : (s : ℤ) ∣ ((30 * p - N / s : ℕ) : ℤ) := by
    rw [hcast]
    exact hint
  have hdivNat : s ∣ 30 * p - N / s := Int.ofNat_dvd.mp hdivInt
  have hsle : s ≤ 30 * p - N / s := Nat.le_of_dvd hpos hdivNat
  omega
