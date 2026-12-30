import Mathlib

-- simp.AI include begin: odd_branch_q1_eq_three_five_least_prime_power sha256=4c9b6e7ad47a32bb90a8e760dc12185190f0d322e5927caab7920b13c4fff5b7
-- simp.AI include begin: odd_branch_q1_eq_three_primes_ge_five sha256=1965d9bf05e6d53e50f8e7e1e18d25af0b5354684cf85ba21153b72ca6039342
-- simp.AI include begin: odd_branch_q1_eq_three_not_three_dvd sha256=75294006b9f856b94fb36c41e15f5f0fa39ff3ac1a9a8f5c353fdc906d740d8a
-- simp.AI include begin: odd_branch_local_congruence_two_q1 sha256=d41ab82d8ba3438738d79a28b10e357675ed32c3dcaddc23819fcd29d985b41b
theorem sum_div_eq_div_add (m p : ℕ) (hpp : Nat.Prime p) (hp : p ∈ m.primeFactors) : ∃ k, (∑ q ∈ m.primeFactors, m / q) = m / p + p * k := by
  have hp_dvd : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add m.primeFactors (fun q => m / q) hp
  have hdvd : p ∣ ∑ q ∈ m.primeFactors.erase p, m / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ m.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ m := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : m = q * (m / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (m / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hpp.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  rw [← hsplit, hk, add_comm]

theorem odd_branch_quad_identity (m q1 q2 : ℕ) (hsum : q1 + q2 = 2 * m) (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) : q1 ^ 2 + 2 * (∑ s ∈ m.primeFactors, m / s) = m * (2 * q1 - 1) := by
  by_cases hq0 : q1 = 0
  · subst hq0
    have hq2 : q2 = 2 * m := by omega
    have hm : m + 2 * (∑ s ∈ m.primeFactors, m / s) = 0 := by
      rw [← hprod, hq2]
      simp
    have hm0 : m = 0 := by omega
    subst hm0
    simp
  · have hqpos : 1 ≤ q1 := by omega
    have hq2 : (q2 : ℤ) = 2 * (m : ℤ) - (q1 : ℤ) := by
      have h := congrArg (fun x : ℕ => (x : ℤ)) hsum
      omega
    have hprodZ : (q1 : ℤ) * (q2 : ℤ) = (m : ℤ) + 2 * ((∑ s ∈ m.primeFactors, m / s : ℕ) : ℤ) := by
      exact_mod_cast hprod
    have htargetZ : (q1 : ℤ) ^ 2 + 2 * ((∑ s ∈ m.primeFactors, m / s : ℕ) : ℤ) = (m : ℤ) * (2 * (q1 : ℤ) - 1) := by
      nlinarith
    have hsub : ((2 * q1 - 1 : ℕ) : ℤ) = 2 * (q1 : ℤ) - 1 := by
      have : 1 ≤ 2 * q1 := by omega
      omega
    rw [← hsub] at htargetZ
    exact_mod_cast htargetZ

theorem odd_branch_q1_sq_mod_m (m q1 q2 : ℕ) (hsum : q1 + q2 = 2 * m) (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) (p : ℕ) (hp : p ∈ m.primeFactors) (hpg : Nat.Prime p) : p ∣ q1 ^ 2 + 2 * (m / p) := by
  obtain ⟨k, hk⟩ := sum_div_eq_div_add m p hpg hp
  have hp_dvd_m : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
  have hquad := odd_branch_quad_identity m q1 q2 hsum hprod
  have hdivL : p ∣ q1 ^ 2 + 2 * (∑ s ∈ m.primeFactors, m / s) := by
    rw [hquad]
    exact hp_dvd_m.mul_right _
  have hB : p ∣ 2 * p * k := ⟨2 * k, by ring⟩
  have hAplusB : p ∣ (q1 ^ 2 + 2 * (m / p)) + 2 * p * k := by
    have heq : q1 ^ 2 + 2 * (m / p) + 2 * p * k = q1 ^ 2 + 2 * (m / p + p * k) := by ring
    rw [heq, ← hk]
    exact hdivL
  have hsub := Nat.dvd_sub hAplusB hB
  simpa using hsub

theorem odd_branch_local_congruence_two_q1 (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hsum : q1 + q2 = 2 * m) (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) (p : ℕ) (hp : p ∈ m.primeFactors) : p ∣ q1 ^ 2 + 2 * (m / p) := by
  exact odd_branch_q1_sq_mod_m m q1 q2 hsum hprod p hp (Nat.mem_primeFactors.mp hp).1
-- simp.AI include end: odd_branch_local_congruence_two_q1

-- simp.AI include begin: not_sq_dvd_of_squarefree sha256=a34d1da1957d7c850e6abfde2411a45e0d6742f4836fa1a858668691ba6f1277
theorem not_sq_dvd_of_squarefree (N s : ℕ) (hsq : Squarefree N) (hs : 2 ≤ s) : ¬ (s ^ 2 ∣ N) := by
  intro hdvd
  have hss : s * s ∣ N := by simpa [pow_two] using hdvd
  have hunit : IsUnit s := hsq s hss
  have hs1 : s = 1 := by simpa using hunit
  omega
-- simp.AI include end: not_sq_dvd_of_squarefree

theorem odd_branch_q1_eq_three_not_three_dvd (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) : (3 : ℕ) ∉ m.primeFactors := by
  intro h3mem
  have hcong := odd_branch_local_congruence_two_q1 m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit 3 h3mem
  rw [hq1eq] at hcong
  have hcong9 : (3 : ℕ) ∣ 9 + 2 * (m / 3) := by
    have h1 : (3 : ℕ) ^ 2 = 9 := by norm_num
    rwa [h1] at hcong
  have h9dvd_m : 3 ∣ m := (Nat.mem_primeFactors.mp h3mem).2.1
  obtain ⟨t, ht⟩ := hcong9
  have htge : 3 ≤ t := by omega
  have h2 : 3 ∣ 2 * (m / 3) := by
    refine ⟨t - 3, ?_⟩
    omega
  have hcop : Nat.Coprime 3 2 := by decide
  have h3dvd_m3 : 3 ∣ m / 3 := hcop.dvd_of_dvd_mul_left h2
  have hmul : 3 * (m / 3) = m := Nat.mul_div_cancel' h9dvd_m
  have hsq : (3 : ℕ) ^ 2 ∣ m := by
    obtain ⟨u, hu⟩ := h3dvd_m3
    refine ⟨u, ?_⟩
    rw [hu] at hmul
    calc m = 3 * (3 * u) := hmul.symm
      _ = (3 : ℕ) ^ 2 * u := by ring
  exact (not_sq_dvd_of_squarefree m 3 hsqm (by norm_num)) hsq
-- simp.AI include end: odd_branch_q1_eq_three_not_three_dvd

-- simp.AI include begin: odd_branch_card_ge_nine_odd_r sha256=3ff86b049e2d7b78e1c58e1d1cc509eb3cbab7019bd28ec90e880f99a94a88d2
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

theorem odd_branch_card_ge_nine_odd_r (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : 9 ≤ m.primeFactors.card ∧ ∀ p ∈ m.primeFactors, 3 ≤ p := by
  have hcard : 9 ≤ m.primeFactors.card :=
    odd_branch_card_ge_nine m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit
  refine ⟨hcard, ?_⟩
  intro p hp
  have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hne2 : p ≠ 2 := by
    intro hpe
    have hm2 : 2 ∣ m := by
      rw [hpe] at hp
      exact Nat.dvd_of_mem_primeFactors hp
    obtain ⟨e, he⟩ := hm2
    obtain ⟨c, hc⟩ := hodd1.mul hodd2
    omega
  have h2 := hpp.two_le
  omega
-- simp.AI include end: odd_branch_card_ge_nine_odd_r

theorem odd_branch_q1_eq_three_primes_ge_five (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) : ∀ p ∈ m.primeFactors, 5 ≤ p := by
  intro p hp
  have hge3 : 3 ≤ p :=
    (odd_branch_card_ge_nine_odd_r m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit).2 p hp
  have hnot3 : (3 : ℕ) ∉ m.primeFactors :=
    odd_branch_q1_eq_three_not_three_dvd m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hle hMfac hsplit hq1eq
  have hpne3 : p ≠ 3 := by
    intro h; rw [h] at hp; exact hnot3 hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpne4 : p ≠ 4 := by
    rintro h; rw [h] at hpprime; exact absurd hpprime (by decide)
  omega
-- simp.AI include end: odd_branch_q1_eq_three_primes_ge_five

-- simp.AI include begin: odd_branch_least_prime_power_floor sha256=d16b4933b23610ec78e11a8f2c43fa6ea7e4dcda255f9e0b97f043368bcafec4
/-! ## Least-prime power floor for a squarefree number -/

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
theorem odd_branch_least_prime_power_floor (m r : ℕ) (hm : 2 ≤ m)
    (hsqm : Squarefree m) (hr : r ∈ m.primeFactors)
    (hrmin : ∀ q ∈ m.primeFactors, r ≤ q) :
    r ^ (m.primeFactors.card - 1) ≤ m / r := by
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hcard1 : 1 ≤ m.primeFactors.card := Finset.one_le_card.mpr ⟨r, hr⟩
  have hprod := prod_primeFactors_squarefree m hsqm
  have hle : ∏ q ∈ m.primeFactors, r ≤ ∏ q ∈ m.primeFactors, q :=
    Finset.prod_le_prod' (fun q hq => hrmin q hq)
  rw [Finset.prod_const] at hle
  have hmul : r ^ (m.primeFactors.card - 1) * r ≤ m := by
    calc r ^ (m.primeFactors.card - 1) * r
        = r ^ (m.primeFactors.card - 1 + 1) := (pow_succ _ _).symm
      _ = r ^ m.primeFactors.card := by rw [Nat.sub_add_cancel hcard1]
      _ ≤ ∏ q ∈ m.primeFactors, q := hle
      _ = m := hprod.symm
  exact (Nat.le_div_iff_mul_le hrprime.pos).mpr hmul
-- simp.AI include end: odd_branch_least_prime_power_floor
theorem odd_branch_q1_eq_three_five_least_prime_power (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) (h5 : (5 : ℕ) ∈ m.primeFactors)
    (hk : 9 ≤ m.primeFactors.card) :
    5 ^ 9 ≤ m := by
  have hge5 : ∀ p ∈ m.primeFactors, 5 ≤ p :=
    odd_branch_q1_eq_three_primes_ge_five m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hle hMfac hsplit hq1eq
  have hfloor := odd_branch_least_prime_power_floor m 5 hm hsqm h5 hge5
  have hsub : 8 ≤ m.primeFactors.card - 1 := by omega
  have hpow : 5 ^ 8 ≤ 5 ^ (m.primeFactors.card - 1) := Nat.pow_le_pow_right (by norm_num) hsub
  have hdiv : 5 ^ 8 ≤ m / 5 := le_trans hpow hfloor
  have h5dvd : 5 ∣ m := (Nat.mem_primeFactors.mp h5).2.1
  have hmul : (m / 5) * 5 = m := by
    rw [mul_comm]
    exact Nat.mul_div_cancel' h5dvd
  calc 5 ^ 9 = 5 ^ 8 * 5 := by norm_num
    _ ≤ (m / 5) * 5 := Nat.mul_le_mul_right 5 hdiv
    _ = m := hmul
-- simp.AI include end: odd_branch_q1_eq_three_five_least_prime_power
theorem odd_branch_q1_eq_three_five_q2_ge_3906327 (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1eq : q1 = 3) (h5 : (5 : ℕ) ∈ m.primeFactors)
    (hk : 9 ≤ m.primeFactors.card) (hmod : q2 % 100 = 27) :
    3906327 ≤ q2 := by
  have hm5 : 5 ^ 9 ≤ m :=
    odd_branch_q1_eq_three_five_least_prime_power m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hle hMfac hsplit hq1eq h5 hk
  have h5pow : (5 : ℕ) ^ 9 = 1953125 := by norm_num
  have hm5' : 1953125 ≤ m := by rw [← h5pow]; exact hm5
  have hq2m : q2 + 3 = 2 * m := by omega
  have hlower : 3906247 ≤ q2 := by omega
  have hdecomp : q2 / 100 * 100 + 27 = q2 := by
    have h := Nat.div_add_mod q2 100
    rw [hmod] at h
    simpa [Nat.mul_comm] using h
  omega
