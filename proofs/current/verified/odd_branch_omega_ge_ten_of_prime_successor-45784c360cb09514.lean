import Mathlib

/-! ## Cardinality package for the odd two-element branch -/

-- simp.AI include begin: odd_branch_omega_M_ge_ten sha256=c5e92e40220aba415d58da1642499deafb9fd9340be4598c827a0e26fc69d38c
/-! ## Cardinality floor 10 on the even cycle side in the odd two-element branch

The side `M = 2*m` of the odd two-element branch has `2 | M` with `4` not dividing
`M`, and `omega(m) >= 9` by `odd_branch_card_ge_nine`; hence `omega(M) = omega(m)+1 >= 10`. -/

-- simp.AI include begin: odd_branch_card_ge_nine sha256=e4fa99d8e0e06e76869eb0d741f68f55721f245f010397eb6cb27a091a07beb7
/-! ## Cardinality floor 9 in the odd two-element branch

The half `m` of the odd branch carries reciprocal excess `S(m) > 1`
(`odd_branch_excess`), and its primes are all odd: `q1*q2 = m + 2*D(m)` is odd,
so `2` cannot divide `m`. Hence the odd-excess envelope
`odd_excess_card_ge_nine` gives `9 <= omega(m)`. -/

-- simp.AI include begin: odd_branch_excess sha256=257da3a5e331b5a21d1c2a3ae95afeb374517793b17a183b72e430f411977807
/-! ## Reciprocal excess on the half of the odd two-element branch

If `q1, q2` are distinct odd primes with `q1 + q2 = 2m` and `q1*q2 = m + 2*D(m)`,
then the larger of `q1, q2` exceeds `m` and the other is at least `3`, so
`3*(m+1) <= q1*q2 = m + 2*D(m)`, hence `m < D(m)`, i.e. `S(m) > 1`. -/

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

theorem odd_branch_excess (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : (1 : ℚ) < ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ := by
  have hq13 : 3 ≤ q1 := by
    have h2 := hq1.two_le
    have hne2 : q1 ≠ 2 := by
      intro h
      rw [h] at hodd1
      obtain ⟨k, hk⟩ := hodd1
      omega
    omega
  have hq23 : 3 ≤ q2 := by
    have h2 := hq2.two_le
    have hne2 : q2 ≠ 2 := by
      intro h
      rw [h] at hodd2
      obtain ⟨k, hk⟩ := hodd2
      omega
    omega
  have hprod : 3 * (m + 1) ≤ q1 * q2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : m + 1 ≤ q2 := by omega
      exact Nat.mul_le_mul hq13 h1
    · have h1 : m + 1 ≤ q1 := by omega
      have := Nat.mul_le_mul hq23 h1
      rwa [mul_comm q2 q1] at this
  have hmD : m < ∑ r ∈ m.primeFactors, m / r := by omega
  rw [inv_sum_eq_div m hm hsqm, one_lt_div (by positivity : (0 : ℚ) < (m : ℚ))]
  exact_mod_cast hmD
-- simp.AI include end: odd_branch_excess

-- simp.AI include begin: odd_excess_card_ge_nine sha256=a53e5c199780f48510367cf1d2a7ac06ad7d8b66c38d49eeb92423d770d54bf6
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

theorem odd_excess_card_ge_nine (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    (h : (1 : ℚ) < ∑ p ∈ S, (p : ℚ)⁻¹) : 9 ≤ S.card := by
  by_contra hlt
  have hcardle : S.card ≤ 8 := by omega
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos S.card S rfl hS
  have h2le : ∑ i ∈ Finset.range S.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 8,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcardle)
      (fun i _ _ => by positivity)
  have h3 : ∑ i ∈ Finset.range 8,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 1 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  linarith
-- simp.AI include end: odd_excess_card_ge_nine

theorem odd_branch_card_ge_nine (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : 9 ≤ m.primeFactors.card := by
  have hex : (1 : ℚ) < ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ :=
    odd_branch_excess m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit
  refine odd_excess_card_ge_nine m.primeFactors ?_ hex
  intro p hp
  refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
  intro hpe
  have hm2 : 2 ∣ m := by
    rw [hpe] at hp
    exact Nat.dvd_of_mem_primeFactors hp
  obtain ⟨e, he⟩ := hm2
  obtain ⟨c, hc⟩ := hodd1.mul hodd2
  omega
-- simp.AI include end: odd_branch_card_ge_nine

theorem odd_branch_omega_M_ge_ten (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : 10 ≤ (2 * m).primeFactors.card := by
  have hcard9 : 9 ≤ m.primeFactors.card :=
    odd_branch_card_ge_nine m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit
  have h2not : (2 : ℕ) ∉ m.primeFactors := by
    intro h
    have hm2 : 2 ∣ m := Nat.dvd_of_mem_primeFactors h
    obtain ⟨e, he⟩ := hm2
    obtain ⟨c, hc⟩ := hodd1.mul hodd2
    omega
  have hun : (2 * m).primeFactors = ({2} : Finset ℕ) ∪ m.primeFactors := by
    rw [Nat.primeFactors_mul (by norm_num) (by omega)]
    congr 1
    exact Nat.Prime.primeFactors (by norm_num : Nat.Prime 2)
  have hcard : (2 * m).primeFactors.card = m.primeFactors.card + 1 := by
    rw [hun, Finset.singleton_union, Finset.card_insert_of_notMem h2not]
  omega
-- simp.AI include end: odd_branch_omega_M_ge_ten

-- simp.AI include begin: odd_branch_two_element_side_card_two sha256=4cc8bcdcc513adee8f9e3403d8f7a48488287ea5926dcbf8977b9e48d54025d7
/-! ## Cardinality of the two-element side

For distinct primes `q1 ≠ q2`, `(q1*q2).primeFactors = {q1, q2}` has cardinality 2. -/

theorem odd_branch_two_element_side_card_two (q1 q2 : ℕ) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2) : (q1 * q2).primeFactors.card = 2 := by
  have hpf : (q1 * q2).primeFactors = {q1, q2} := by
    rw [Nat.primeFactors_mul hq1.ne_zero hq2.ne_zero,
      Nat.Prime.primeFactors hq1, Nat.Prime.primeFactors hq2,
      Finset.singleton_union]
  rw [hpf, Finset.card_pair hne]
-- simp.AI include end: odd_branch_two_element_side_card_two

theorem odd_branch_omega_ge_ten_of_prime_successor (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2)
    (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    10 ≤ (2 * m).primeFactors.card ∧ (q1 * q2).primeFactors.card = 2 :=
  ⟨odd_branch_omega_M_ge_ten m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit,
   odd_branch_two_element_side_card_two q1 q2 hq1 hq2 hne⟩
