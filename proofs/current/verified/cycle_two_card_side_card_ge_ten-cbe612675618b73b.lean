import Mathlib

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

-- simp.AI include begin: sum_inv_prime_card_le_nine sha256=85f2cfd04754ecc73ae58a03e81dbece8f2d62c1d0ce23942ad3a126474553c8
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

theorem sum_inv_prime_card_le_nine (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (hcard : T.card ≤ 9) : ∑ p ∈ T, (p : ℚ)⁻¹ < 3 / 2 := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hpos : ∀ x : ℕ, Nat.Prime x → 0 < x := fun x hx => hx.pos
  have h1 := sum_inv_le_nth Nat.Prime hinf hpos T.card T rfl hT
  have h2 : ∑ i ∈ Finset.range T.card, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 9, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  have h3 : ∑ i ∈ Finset.range 9, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ < 3 / 2 := by
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩ := nth_values.1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [v8, v7, v6, v5, v4, v3, v2, v1, v0]
    norm_num
  linarith
-- simp.AI include end: sum_inv_prime_card_le_nine

-- simp.AI include begin: deriv_prime_eq_one sha256=dd5725a36323545dd6aba596e5380bcf8c5f57438446ac55d9cdde1a8ff98f90
theorem deriv_prime_eq_one (p : ℕ) (hp : Nat.Prime p) :
    (∑ q ∈ p.primeFactors, p / q) = 1 := by
  rw [hp.primeFactors, Finset.sum_singleton, Nat.div_self hp.pos]
-- simp.AI include end: deriv_prime_eq_one

theorem cycle_two_card_side_card_ge_ten (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hcardM : M.primeFactors.card = 2) :
    10 ≤ N.primeFactors.card := by
  obtain ⟨-, hSQ, -⟩ := recip_sum_eq_div_of_cycle M N hM hN hsqM hsqN hMN hNM
  obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp hcardM
  have hp_mem : p ∈ M.primeFactors := by rw [hset]; simp
  have hq_mem : q ∈ M.primeFactors := by rw [hset]; simp
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
  have hp_pos : 0 < p := hp_prime.pos
  have hq_pos : 0 < q := hq_prime.pos
  have hMfac : M = p * q := by
    have h := Nat.prod_primeFactors_of_squarefree hsqM
    rw [hset] at h
    rw [Finset.prod_pair hpq] at h
    exact h.symm
  have hMdp : M / p = q := by rw [hMfac, Nat.mul_div_cancel_left q hp_pos]
  have hMdq : M / q = p := by rw [hMfac, Nat.mul_div_cancel p hq_pos]
  have hNfac : N = p + q := by
    rw [← hMN, hset, Finset.sum_pair hpq, hMdp, hMdq]
    omega
  by_contra hcon
  have hcard9 : N.primeFactors.card ≤ 9 := by omega
  have hbound : (∑ r ∈ N.primeFactors, (r : ℚ)⁻¹) < 3 / 2 :=
    sum_inv_prime_card_le_nine N.primeFactors
      (fun r hr => Nat.prime_of_mem_primeFactors hr) hcard9
  rw [hSQ] at hbound
  have hcast : (M : ℚ) / N = (p : ℚ) * (q : ℚ) / ((p : ℚ) + (q : ℚ)) := by
    rw [hMfac, hNfac]
    push_cast
    ring
  rw [hcast] at hbound
  have hden : (0 : ℚ) < (p : ℚ) + (q : ℚ) := by positivity
  rw [div_lt_iff₀ hden] at hbound
  have hlt : 2 * ((p : ℚ) * (q : ℚ)) < 3 * ((p : ℚ) + (q : ℚ)) := by linarith
  have hp2n : 2 ≤ p := hp_prime.two_le
  have hq2n : 2 ≤ q := hq_prime.two_le
  rcases (show p = 2 ∨ q = 2 ∨ (3 ≤ p ∧ 3 ≤ q) by omega) with h2p | h2q | hbig
  · subst h2p
    have hqne : q ≠ 2 := fun h => hpq h.symm
    have hqltQ : (q : ℚ) < 6 := by nlinarith [hlt]
    have hqlt : q < 6 := by exact_mod_cast hqltQ
    interval_cases q
    · exact hqne rfl
    · have hN5 : N = 5 := by omega
      have hM6 : M = 6 := by omega
      rw [hN5, deriv_prime_eq_one 5 (by norm_num), hM6] at hNM
      norm_num at hNM
    · norm_num at hq_prime
    · have hN7 : N = 7 := by omega
      have hM10 : M = 10 := by omega
      rw [hN7, deriv_prime_eq_one 7 (by norm_num), hM10] at hNM
      norm_num at hNM
  · subst h2q
    have hpne : p ≠ 2 := fun h => hpq h
    have hpltQ : (p : ℚ) < 6 := by nlinarith [hlt]
    have hplt : p < 6 := by exact_mod_cast hpltQ
    interval_cases p
    · exact hpne rfl
    · have hN5 : N = 5 := by omega
      have hM6 : M = 6 := by omega
      rw [hN5, deriv_prime_eq_one 5 (by norm_num), hM6] at hNM
      norm_num at hNM
    · norm_num at hp_prime
    · have hN7 : N = 7 := by omega
      have hM10 : M = 10 := by omega
      rw [hN7, deriv_prime_eq_one 7 (by norm_num), hM10] at hNM
      norm_num at hNM
  · obtain ⟨hp3n, hq3n⟩ := hbig
    have hp3q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3n
    have hq3q : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq3n
    have hprod : (0 : ℚ) ≤ ((p : ℚ) - 3) * ((q : ℚ) - 3) := by
      apply mul_nonneg <;> linarith
    nlinarith [hprod, hp3q, hq3q, hlt]
