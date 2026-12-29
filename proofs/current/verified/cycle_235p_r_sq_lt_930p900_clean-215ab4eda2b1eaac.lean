import Mathlib

-- simp.AI include begin: cycle_235p_r_sq_lt_N_clean sha256=fa4026a377fd14c16d0aeb586b027e95decd878e26347eb1faae19d84e5b50f0
-- simp.AI include begin: cycle_235p_card_ge_fiftysix sha256=297d84933b4b0560e503b4ed25b39b605d483c07bb0ea3ea26f4dee565397de0
set_option maxRecDepth 20000

theorem nth_of_count_aux (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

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

theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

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

theorem sum_inv_le_card_thirtyone_seven (T : Finset ℕ) (hT : ∀ q ∈ T, Nat.Prime q ∧ 7 ≤ q) (hcard : T.card ≤ 31) : ∑ q ∈ T, (q : ℚ)⁻¹ < 210 / 247 := by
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
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 15 = 67 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 16 = 71 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 17 = 73 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 18 = 79 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 19 = 83 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 20 = 89 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 21 = 97 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 22 = 101 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 23 = 103 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 24 = 107 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 25 = 109 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 26 = 113 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 27 = 127 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 28 = 131 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 29 = 137 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 30 = 139) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact nth_of_count_aux _ _ _ (by norm_num) (by decide)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩ := hv
  have hle : ∑ i ∈ Finset.range T.card, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 31, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hcard)
      (fun i _ _ => by positivity)
  have hsum : ∑ i ∈ Finset.range 31,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹ < 210 / 247 := by
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30]
    norm_num
  linarith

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

theorem cycle_235p_card_ge_thirtytwo (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) : 32 ≤ N.primeFactors.card := by
  by_contra h
  have hcard : N.primeFactors.card ≤ 31 := by omega
  have hT : ∀ q ∈ N.primeFactors, Nat.Prime q ∧ 7 ≤ q := by
    intro q hq
    exact ⟨Nat.prime_of_mem_primeFactors hq, primeFactors_235p_ge_seven p N q hp hp7 hN hq⟩
  have hle := sum_inv_le_card_thirtyone_seven N.primeFactors hT hcard
  have hge := cycle_235p_sum_ge p N hp hp7 hsq hN hderiv
  linarith

theorem sum_inv_le_card_fiftyfive_seven (T : Finset ℕ) (hT : ∀ q ∈ T, Nat.Prime q ∧ 7 ≤ q)
    (hcard : T.card ≤ 55) : ∑ q ∈ T, (q : ℚ)⁻¹ < 3000 / 3103 := by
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
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 15 = 67 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 16 = 71 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 17 = 73 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 18 = 79 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 19 = 83 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 20 = 89 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 21 = 97 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 22 = 101 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 23 = 103 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 24 = 107 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 25 = 109 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 26 = 113 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 27 = 127 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 28 = 131 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 29 = 137 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 30 = 139 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 31 = 149 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 32 = 151 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 33 = 157 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 34 = 163 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 35 = 167 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 36 = 173 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 37 = 179 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 38 = 181 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 39 = 191 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 40 = 193 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 41 = 197 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 42 = 199 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 43 = 211 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 44 = 223 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 45 = 227 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 46 = 229 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 47 = 233 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 48 = 239 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 49 = 241 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 50 = 251 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 51 = 257 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 52 = 263 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 53 = 269 ∧
      Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) 54 = 271) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact nth_of_count_aux _ _ _ (by norm_num) (by decide)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46,
    h47, h48, h49, h50, h51, h52, h53, h54⟩ := hv
  have hle : ∑ i ∈ Finset.range T.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 55,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hcard)
      (fun i _ _ => by positivity)
  have hsum : ∑ i ∈ Finset.range 55,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹ < 3000 / 3103 := by
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
      h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44,
      h45, h46, h47, h48, h49, h50, h51, h52, h53, h54]
    norm_num
  linarith

theorem seven_pow_card_le_of_primeFactors_ge_seven (N : ℕ) (hsq : Squarefree N)
    (hge : ∀ r ∈ N.primeFactors, 7 ≤ r) : 7 ^ N.primeFactors.card ≤ N := by
  have hN : N = ∏ p ∈ N.primeFactors, p := prod_primeFactors_squarefree N hsq
  calc 7 ^ N.primeFactors.card
      = ∏ _p ∈ N.primeFactors, (7 : ℕ) := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ N.primeFactors, p :=
        Finset.prod_le_prod (fun p hp => hge p hp)
    _ = N := hN.symm

theorem cycle_235p_card_ge_fiftysix (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) :
    56 ≤ N.primeFactors.card := by
  by_contra hlt
  have hcard55 : N.primeFactors.card ≤ 55 := by omega
  have hcard32 : 32 ≤ N.primeFactors.card :=
    cycle_235p_card_ge_thirtytwo p N hp hp7 hsq hN hderiv
  have hge7 : ∀ r ∈ N.primeFactors, 7 ≤ r :=
    fun r hr => primeFactors_235p_ge_seven p N r hp hp7 hN hr
  have hT : ∀ q ∈ N.primeFactors, Nat.Prime q ∧ 7 ≤ q :=
    fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, hge7 q hq⟩
  have henv := sum_inv_le_card_fiftyfive_seven N.primeFactors hT hcard55
  have hN2 : 2 ≤ N := by omega
  have hsum : ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ = (30 * (p : ℚ)) / (N : ℚ) := by
    rw [inv_sum_eq_div N hN2 hsq, hderiv]
    push_cast
    ring
  have hlt2 : (30 * (p : ℚ)) / (N : ℚ) < 3000 / 3103 := by
    rw [← hsum]; exact henv
  have hNq : (N : ℚ) = 31 * (p : ℚ) + 30 := by
    rw [hN]; push_cast; ring
  have hden : (0 : ℚ) < (N : ℚ) := by
    rw [hNq]; positivity
  have hp_lt : (p : ℚ) < 1000 := by
    rw [div_lt_iff₀ hden] at hlt2
    rw [hNq] at hlt2
    nlinarith [hlt2]
  have hNbig : 7 ^ 32 ≤ N := by
    have h1 := seven_pow_card_le_of_primeFactors_ge_seven N hsq hge7
    have h2 : 7 ^ 32 ≤ 7 ^ N.primeFactors.card :=
      Nat.pow_le_pow_right (by norm_num) hcard32
    exact le_trans h2 h1
  have hbig : 7 ^ 32 ≤ 31 * p + 30 := by rw [← hN]; exact hNbig
  have h7pow : (31030 : ℕ) ≤ 7 ^ 32 := by norm_num
  have h31030 : (31030 : ℕ) ≤ 31 * p + 30 := le_trans h7pow hbig
  have hp_ge : 1000 ≤ p := by omega
  have h2 : (1000 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_ge
  linarith
-- simp.AI include end: cycle_235p_card_ge_fiftysix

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

-- simp.AI include begin: cycle_235p_r_sq_lt_N sha256=23c8416d3e47ff0055ceb0966624ab18db118ede2e54986c739faf8208e3e760
-- simp.AI include begin: cycle_235p_least_prime_lt_card_mul sha256=4b849414f282fa6bbf8738e0d57adbf603b4ac5a747044e3aa8fe6eb50e5a754
-- cycle_235p_least_prime_lt_card_mul

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem cycle_235p_least_prime_lt_card_mul (p N r : ℕ) (hp7 : 7 ≤ p) (hpbig : 870 < p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    29 * r < 30 * N.primeFactors.card := by
  have hN2 : 2 ≤ N := by omega
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrpos : 0 < r := hrprime.pos
  have hsum_le :
      (∑ q ∈ N.primeFactors, ((q : ℚ)⁻¹))
        ≤ (N.primeFactors.card : ℚ) * ((r : ℚ)⁻¹) := by
    calc
      (∑ q ∈ N.primeFactors, ((q : ℚ)⁻¹))
          ≤ ∑ q ∈ N.primeFactors, ((r : ℚ)⁻¹) := by
            apply Finset.sum_le_sum
            intro q hq
            have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
            have hqr : r ≤ q := hrmin q hq
            have hrq0 : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hrpos
            have hqrq : (r : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqr
            exact inv_anti₀ hrq0 hqrq
      _ = (N.primeFactors.card : ℚ) * ((r : ℚ)⁻¹) := by simp
  have hinv :
      (∑ q ∈ N.primeFactors, ((q : ℚ)⁻¹)) = (30 * (p : ℚ)) / (N : ℚ) := by
    rw [inv_sum_eq_div N hN2 hsq, hderiv]
    push_cast
    ring
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  have hNq : (N : ℚ) = 31 * (p : ℚ) + 30 := by exact_mod_cast hN
  have hpbigq : (870 : ℚ) < (p : ℚ) := by exact_mod_cast hpbig
  have hratio : (29 : ℚ) / 30 < (30 * (p : ℚ)) / (N : ℚ) := by
    rw [lt_div_iff₀ hNpos]
    nlinarith
  have hcardq : (29 : ℚ) / 30 < (N.primeFactors.card : ℚ) * ((r : ℚ)⁻¹) := by
    rw [← hinv] at hratio
    exact lt_of_lt_of_le hratio hsum_le
  by_contra hnot
  have hle_nat : 30 * N.primeFactors.card ≤ 29 * r := by omega
  have hle_q : (N.primeFactors.card : ℚ) * ((r : ℚ)⁻¹) ≤ (29 : ℚ) / 30 := by
    have hcast : (30 : ℚ) * (N.primeFactors.card : ℚ) ≤ 29 * (r : ℚ) := by
      exact_mod_cast hle_nat
    have hrqpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hrpos
    have hdiv : (N.primeFactors.card : ℚ) / (r : ℚ) ≤ (29 : ℚ) / 30 := by
      rw [div_le_iff₀ hrqpos]
      nlinarith
    simpa [div_eq_mul_inv] using hdiv
  exact not_lt_of_ge hle_q hcardq
-- simp.AI include end: cycle_235p_least_prime_lt_card_mul

-- simp.AI include begin: cycle_235p_card_le_cofactor_count sha256=49104bec123bdcd652b0de25cc43cc3d9a3a5b63de8870d01ff73eb57d10e791
-- simp.AI include begin: cofactor_235p_injective sha256=518e4944972c0cd5cc0ee104ba2a314d6fbf82dd6aa7c74d467ab85551f979d2
theorem cofactor_235p_injective (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ r ∈ N.primeFactors, N / r) = 30 * p) :
    ∀ q ∈ N.primeFactors, ∀ s ∈ N.primeFactors,
      (30 * p - N / q) = (30 * p - N / s) → q = s := by
  intro q hq s hs heq
  have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hsP : Nat.Prime s := Nat.prime_of_mem_primeFactors hs
  have hq2 : 2 ≤ q := hqP.two_le
  have hs2 : 2 ≤ s := hsP.two_le
  have hqD : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hsD : s ∣ N := Nat.dvd_of_mem_primeFactors hs
  have hnpos : 0 < N := by omega
  have hltq : N < (30 * p) * q := by nlinarith
  have hlts : N < (30 * p) * s := by nlinarith
  have hbq : N / q < 30 * p := Nat.div_lt_of_lt_mul (by rwa [mul_comm (30 * p) q] at hltq)
  have hbs : N / s < 30 * p := Nat.div_lt_of_lt_mul (by rwa [mul_comm (30 * p) s] at hlts)
  have h1 : N / q = N / s := by omega
  have h2 : q * (N / q) = N := Nat.mul_div_cancel' hqD
  have h3 : s * (N / s) = N := Nat.mul_div_cancel' hsD
  have h4 : q * (N / s) = s * (N / s) := by
    calc q * (N / s) = q * (N / q) := by rw [h1]
      _ = N := h2
      _ = s * (N / s) := h3.symm
  have hm : 0 < N / s := Nat.div_pos (Nat.le_of_dvd hnpos hsD) (by omega)
  exact Nat.mul_right_cancel (n := q) (k := s) hm h4
-- simp.AI include end: cofactor_235p_injective

theorem cycle_235p_card_le_cofactor_count (p N r : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    N.primeFactors.card ≤ N / r := by
  have hrpos : 0 < r := (Nat.mem_primeFactors.mp hr).1.pos
  have hNr_le : N / r ≤ 30 * p := by
    have hr2 : 2 ≤ r := (Nat.mem_primeFactors.mp hr).1.two_le
    have hp2 : 2 ≤ p := hp.two_le
    have hNle2 : N ≤ 2 * (30 * p) := by
      rw [hN]
      omega
    have hNle : N ≤ r * (30 * p) :=
      le_trans hNle2 (Nat.mul_le_mul_right (30 * p) hr2)
    exact Nat.div_le_of_le_mul hNle

  have hmap : Set.MapsTo (fun q : ℕ => 30 * p - N / q)
      (↑N.primeFactors : Set ℕ)
      (↑(Finset.Ico (30 * p - N / r) (30 * p)) : Set ℕ) := by
    intro q hq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hq ⊢
    have hqr : r ≤ q := hrmin q hq
    have hdivle : N / q ≤ N / r := Nat.div_le_div_left hqr hrpos
    have hqprime : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
    have hqpos : 0 < q := hqprime.pos
    have hNpos : 0 < N := by
      rw [hN]
      omega
    have hqleN : q ≤ N := Nat.le_of_dvd hNpos (Nat.dvd_of_mem_primeFactors hq)
    have hdivpos : 0 < N / q := Nat.div_pos hqleN hqpos
    have hNq_le : N / q ≤ 30 * p := le_trans hdivle hNr_le
    constructor
    · exact Nat.sub_le_sub_left hdivle (30 * p)
    · exact Nat.sub_lt_self hdivpos hNq_le

  have hinj : Set.InjOn (fun q : ℕ => 30 * p - N / q)
      (↑N.primeFactors : Set ℕ) := by
    intro q hq s hs hEq
    exact cofactor_235p_injective p N hp hp7 hsq hN hderiv q hq s hs hEq

  have hcard :=
    Finset.card_le_card_of_injOn (fun q : ℕ => 30 * p - N / q) hmap hinj
  rw [Nat.card_Ico] at hcard
  rw [Nat.sub_sub_self hNr_le] at hcard
  exact hcard
-- simp.AI include end: cycle_235p_card_le_cofactor_count

theorem cycle_235p_r_sq_lt_N (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hpbig : 870 < p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    29 * r ^ 2 < 30 * N := by
  have hcard := cycle_235p_least_prime_lt_card_mul p N r hp7 hpbig hsq hN hderiv hr hrmin
  have hcle := cycle_235p_card_le_cofactor_count p N r hp hp7 hsq hN hderiv hr hrmin
  have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  have hrd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have h30 : 30 * N.primeFactors.card ≤ 30 * (N / r) := by omega
  have h1 : 29 * r < 30 * (N / r) := lt_of_lt_of_le hcard h30
  have h2 : 29 * r * r < 30 * (N / r) * r := Nat.mul_lt_mul_of_pos_right h1 hrpos
  have hmul : r * (N / r) = N := Nat.mul_div_cancel' hrd
  have h3 : 30 * (N / r) * r = 30 * N := by
    rw [mul_assoc, mul_comm (N / r) r, hmul]
  have h4 : 29 * r * r < 30 * N := by rw [← h3]; exact h2
  rw [pow_two]
  simpa [mul_assoc] using h4
-- simp.AI include end: cycle_235p_r_sq_lt_N

theorem cycle_235p_r_sq_lt_N_clean (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) : 29 * r ^ 2 < 30 * N := by
  have h56 := cycle_235p_card_ge_fiftysix p N hp hp7 hsq hN hderiv
  have hcard16 : 16 ≤ N.primeFactors.card := by omega
  have hfloor := cycle_235p_p_floor_verified p N hp hp7 hsq hN hcard16
  have hpbig : 870 < p := by omega
  exact cycle_235p_r_sq_lt_N p N r hp hp7 hpbig hsq hN hderiv hr hrmin
-- simp.AI include end: cycle_235p_r_sq_lt_N_clean

theorem cycle_235p_r_sq_lt_930p900_clean (p N r : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hsq : Squarefree N) (hN : N = 31 * p + 30) (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) : 29 * r ^ 2 < 930 * p + 900 := by
  have h := cycle_235p_r_sq_lt_N_clean p N r hp hp7 hsq hN hderiv hr hrmin
  rw [hN] at h
  omega
