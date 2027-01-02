import Mathlib

-- simp.AI include begin: odd_branch_card_ge_fiftysix sha256=4f2e36c92f3d76e0222df3417a66784e9f53d830ccd03601e3da43b08b28f65f
-- simp.AI include begin: odd_branch_u_gt_two sha256=9e7f627ed66229c5fe3966dc2344622ca63bb43a50084ab4ea5aac6fd81617a7
-- simp.AI include begin: odd_branch_u_exact sha256=50fb8d69c8de3ea69725e0891820290021d1d821821d962a43cb52810a1ea0c7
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

theorem odd_branch_u_exact (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹) = (q1 : ℚ) - 1 / 2 - (q1 : ℚ) ^ 2 / (2 * (m : ℚ)) := by
  have hmq : (m : ℚ) ≠ 0 := by
    have h : 0 < m := by omega
    have h' : (0 : ℚ) < (m : ℚ) := by exact_mod_cast h
    exact ne_of_gt h'
  have hsplit' : (q1 : ℚ) * (q2 : ℚ)
      = (m : ℚ) + 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) := by
    exact_mod_cast hsplit
  have hMfac' : (q1 : ℚ) + (q2 : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hMfac
  have hq2 : (q2 : ℚ) = 2 * (m : ℚ) - (q1 : ℚ) := by linarith [hMfac']
  have hS : 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ)
      = (q1 : ℚ) * (2 * (m : ℚ)) - (q1 : ℚ) ^ 2 - (m : ℚ) := by
    have h := hsplit'
    rw [hq2] at h
    nlinarith [h]
  rw [inv_sum_eq_div m hm hsqm]
  have h2 : ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ)
      = ((q1 : ℚ) * (2 * (m : ℚ)) - (q1 : ℚ) ^ 2 - (m : ℚ)) / 2 := by
    rw [← hS]; ring
  rw [h2]
  field_simp
  ring
-- simp.AI include end: odd_branch_u_exact

-- simp.AI include begin: odd_branch_q1_sq_lt_m sha256=9f98d1c744df1417e74d80cc2638bb68f395678995986063b3b95a38f8f81737
-- branch envelope sink: includes below provide supporting declarations

-- simp.AI include begin: odd_branch_q1_sq_lt_m_core sha256=ec6029c87c11f5b00e598154fbc29b5ac3312607390d29f027d0ea8719eb414f
theorem recipsum_le_card (S : Finset ℕ) (h2 : ∀ q ∈ S, 2 ≤ q) :
    ∑ q ∈ S, (q : ℚ)⁻¹ ≤ (S.card : ℚ) := by
  have h1 : ∀ q ∈ S, (q : ℚ)⁻¹ ≤ 1 := by
    intro q hq
    have hqpos : (0 : ℚ) < (q : ℚ) := by
      have hq2 : 2 ≤ q := h2 q hq
      exact_mod_cast (by omega : 0 < q)
    have hq1 : (1 : ℚ) ≤ (q : ℚ) := by
      have hq2 : 2 ≤ q := h2 q hq
      exact_mod_cast (by omega : 1 ≤ q)
    have hmul := mul_le_mul_of_nonneg_right hq1 (inv_nonneg.mpr hqpos.le)
    rw [one_mul, mul_inv_cancel₀ hqpos.ne'] at hmul
    exact hmul
  calc ∑ q ∈ S, (q : ℚ)⁻¹ ≤ ∑ q ∈ S, (1 : ℚ) := Finset.sum_le_sum (fun q hq => h1 q hq)
    _ = (S.card : ℚ) := by simp

theorem two_k_add_one_sq_lt_two_pow (k : ℕ) (hk : 12 ≤ k) : (2 * k + 1) ^ 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (2 * (k + 1) + 1) ^ 2 < 2 * (2 * k + 1) ^ 2 := by
      have hk12 : 12 ≤ k := hk
      nlinarith
    have hmul : 2 * (2 * k + 1) ^ 2 < 2 * 2 ^ k := by
      have hsq : (2 * k + 1) ^ 2 < 2 ^ k := ih
      nlinarith
    have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by
      rw [pow_succ]
      ring
    exact lt_of_lt_of_eq (lt_trans hstep hmul) hpow

theorem odd_branch_q1_sq_lt_m_core (m q1 : ℕ) (hsqm : Squarefree m)
    (hcard : 12 ≤ m.primeFactors.card)
    (hbound : (q1 : ℚ) < 1 + 2 * (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹)) :
    q1 ^ 2 < m := by
  have hu : (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹) ≤ (m.primeFactors.card : ℚ) :=
    recipsum_le_card m.primeFactors (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)
  have harith : (2 * m.primeFactors.card + 1) ^ 2 < 2 ^ m.primeFactors.card :=
    two_k_add_one_sq_lt_two_pow m.primeFactors.card hcard
  have hbig : 2 ^ m.primeFactors.card ≤ m := by
    have hprod := Nat.prod_primeFactors_of_squarefree hsqm
    have hle : (∏ p ∈ m.primeFactors, (2 : ℕ)) ≤ ∏ p ∈ m.primeFactors, p := by
      apply Finset.prod_le_prod
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    calc 2 ^ m.primeFactors.card = ∏ p ∈ m.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p := hle
      _ = m := hprod
  have hlt : q1 < 2 * m.primeFactors.card + 1 := by
    have hcast : (q1 : ℚ) < ((2 * m.primeFactors.card + 1 : ℕ) : ℚ) := by
      push_cast
      nlinarith [hbound, hu]
    exact_mod_cast hcast
  have hsq : q1 ^ 2 < (2 * m.primeFactors.card + 1) ^ 2 := by nlinarith [hlt]
  calc q1 ^ 2 < (2 * m.primeFactors.card + 1) ^ 2 := hsq
    _ < 2 ^ m.primeFactors.card := harith
    _ ≤ m := hbig
-- simp.AI include end: odd_branch_q1_sq_lt_m_core

-- simp.AI include begin: odd_branch_card_ge_twelve sha256=c82dfc89de0b7289ddfdbe802b46dfe94c1f749b59d8e62d8cdc6ced0dedfad4
/-! ## Cardinality floor 12 in the odd two-element branch

Strengthens `odd_branch_card_ge_nine`: the strengthened excess bound
`5*m <= 2*D(m) + 9` (`odd_branch_excess_five_halves`) forces `S(m) >= 5/2 - 9/(2m)`,
while `m` odd squarefree with at least 9 prime factors has `m >= 3^9`, and any
odd-prime set of at most 11 elements has reciprocal sum below `1/3+...+1/37 < 1.10`.
Hence `omega(m) >= 12`. -/

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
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

-- simp.AI include begin: odd_branch_excess_five_halves sha256=d719a694da459476db86dbc996934ef83f250ee5b44c8ae47c3f2e57ca0c1a58
/-! ## Strengthened excess bound in the odd two-element branch

If `q1, q2` are distinct odd primes with `q1 + q2 = 2m` and
`q1*q2 = m + 2*D(m)`, then `(q1 - 3)*(q2 - 3) >= 0` gives
`q1*q2 + 9 >= 3*q1 + 3*q2 = 6*m`, so `5*m - 9 <= 2*D(m)`, i.e.
`S(m) >= 5/2 - 9/(2m)`. -/

theorem odd_branch_excess_five_halves (m q1 q2 : ℕ) (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : 5 * m ≤ 2 * (∑ r ∈ m.primeFactors, m / r) + 9 := by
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
  have hmain : 6 * m ≤ q1 * q2 + 9 := by
    have hZ : (6 * (m : ℤ)) ≤ (q1 : ℤ) * (q2 : ℤ) + 9 := by
      have h1 : (3 : ℤ) ≤ (q1 : ℤ) := by exact_mod_cast hq13
      have h2 : (3 : ℤ) ≤ (q2 : ℤ) := by exact_mod_cast hq23
      have hsum : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hMfac
      have hfac : (0 : ℤ) ≤ ((q1 : ℤ) - 3) * ((q2 : ℤ) - 3) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [hfac, hsum]
    exact_mod_cast hZ
  omega
-- simp.AI include end: odd_branch_excess_five_halves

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

-- simp.AI include begin: odd_branch_m_odd sha256=6937bfb2cdd5cdcd5d9128e87e97c24aa96f29943612bf7a1ec421c2beff5eb1
theorem odd_branch_m_odd (m q1 q2 : ℕ) (hodd1 : Odd q1) (hodd2 : Odd q2) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : Odd m := by
  have hoddprod : Odd (q1 * q2) := hodd1.mul hodd2
  by_contra h
  have heven : Even m := Nat.not_odd_iff_even.mp h
  obtain ⟨a, ha⟩ := heven
  obtain ⟨c, hc⟩ := hoddprod
  omega
-- simp.AI include end: odd_branch_m_odd

-- simp.AI include begin: odd_branch_m_lower sha256=7e01eb160472a4e3953f8f63ec1eaadc85db8a1f0e4e6c093c23aa006b9a3ed1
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
theorem odd_branch_m_lower (m : ℕ) (hodd : Odd m) (hsq : Squarefree m)
    (hk : 9 ≤ m.primeFactors.card) : 3 ^ 9 ≤ m := by
  have hprod : m = ∏ p ∈ m.primeFactors, p := prod_primeFactors_squarefree m hsq
  have h3 : ∀ p ∈ m.primeFactors, 3 ≤ p := by
    intro p hp
    have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      intro hp2
      have h2dvd : 2 ∣ m := by rw [← hp2]; exact hpdvd
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨j, hj⟩ := even_iff_two_dvd.mpr h2dvd
      omega
    have htwo : 2 ≤ p := hp'.two_le
    omega
  have hpow : 3 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.pow_card_le_prod m.primeFactors (fun p => p) 3 h3
  have h9 : 3 ^ 9 ≤ 3 ^ m.primeFactors.card :=
    Nat.pow_le_pow_right (by norm_num) hk
  omega
-- simp.AI include end: odd_branch_m_lower
theorem odd_branch_card_ge_twelve (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    12 ≤ m.primeFactors.card := by
  have h9 : 9 ≤ m.primeFactors.card :=
    odd_branch_card_ge_nine m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit
  have hmodd : Odd m := odd_branch_m_odd m q1 q2 hodd1 hodd2 hsplit
  have hmfloor : 3 ^ 9 ≤ m := odd_branch_m_lower m hmodd hsqm h9
  have h5 : 5 * m ≤ 2 * (∑ r ∈ m.primeFactors, m / r) + 9 :=
    odd_branch_excess_five_halves m q1 q2 hm hq1 hq2 hodd1 hodd2 hne hMfac hsplit
  by_contra hcon
  have hcard : m.primeFactors.card ≤ 11 := by omega
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hSodd : ∀ p ∈ m.primeFactors, Nat.Prime p ∧ p ≠ 2 := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    intro hpe
    have h2dvd : 2 ∣ m := by
      rw [← hpe]
      exact Nat.dvd_of_mem_primeFactors hp
    obtain ⟨a, ha⟩ := hmodd
    obtain ⟨b, hb⟩ := even_iff_two_dvd.mpr h2dvd
    omega
  have hup1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos
      m.primeFactors.card m.primeFactors rfl hSodd
  have hup2 : ∑ i ∈ Finset.range m.primeFactors.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 11,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  have hup3 : ∑ i ∈ Finset.range 11,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 5 / 2 - 9 / (2 * (3 : ℚ) ^ 9) := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  have hlow : 5 / 2 - 9 / (2 * (3 : ℚ) ^ 9) ≤ ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ := by
    rw [inv_sum_eq_div m hm hsqm]
    have hcast : (5 : ℚ) * (m : ℚ) ≤ 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) + 9 := by
      exact_mod_cast h5
    have hm0 : (0 : ℚ) < (m : ℚ) := by positivity
    have hfloor : ((3 : ℚ)) ^ 9 ≤ (m : ℚ) := by exact_mod_cast hmfloor
    have hD : 5 / 2 - 9 / (2 * (m : ℚ))
        ≤ ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) / (m : ℚ) := by
      rw [le_div_iff₀ hm0]
      have hmul : (5 / 2 - 9 / (2 * (m : ℚ))) * (m : ℚ) = (5 * (m : ℚ) - 9) / 2 := by
        field_simp
      rw [hmul]
      linarith
    have hmono : 9 / (2 * (m : ℚ)) ≤ 9 / (2 * (3 : ℚ) ^ 9) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith
    linarith
  linarith
-- simp.AI include end: odd_branch_card_ge_twelve

-- simp.AI include begin: odd_branch_smaller_prime_recip_bound sha256=43dbc1992273c5c32984a95c9d20da11793fbb8be656466d450fcbe30ea61dcc
-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem odd_branch_smaller_prime_recip_bound (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    (q1 : ℚ) < 1 + 2 * (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹) := by
  have hlt : q1 < q2 := lt_of_le_of_ne hle hne
  have hq2 : m < q2 := by omega
  have hq1pos : 0 < q1 := by
    by_contra h
    have h0 : q1 = 0 := by omega
    rw [h0, zero_mul] at hsplit
    omega
  have hqm : q1 * m < m + 2 * (∑ r ∈ m.primeFactors, m / r) := by
    have h1 : q1 * m < q1 * q2 := Nat.mul_lt_mul_of_pos_left hq2 hq1pos
    rw [hsplit] at h1
    exact h1
  have hm0 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hcast : (q1 : ℚ) * (m : ℚ)
      < (m : ℚ) + 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) := by
    exact_mod_cast hqm
  have hdiv : (q1 : ℚ)
      < ((m : ℚ) + 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ)) / (m : ℚ) := by
    rw [lt_div_iff₀ hm0]
    simpa [mul_comm] using hcast
  have hsum : ∑ r ∈ m.primeFactors, (r : ℚ)⁻¹
      = ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) / (m : ℚ) :=
    inv_sum_eq_div m (by omega) hsqm
  have hrhs : 1 + 2 * (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹)
      = ((m : ℚ) + 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ)) / (m : ℚ) := by
    rw [hsum]
    have hmne : (m : ℚ) ≠ 0 := ne_of_gt hm0
    field_simp [hmne] <;> ring
  rw [hrhs]
  exact hdiv
-- simp.AI include end: odd_branch_smaller_prime_recip_bound

theorem odd_branch_q1_sq_lt_m (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    q1 ^ 2 < m := by
  have hcard : 12 ≤ m.primeFactors.card :=
    odd_branch_card_ge_twelve m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit
  have hbound : (q1 : ℚ) < 1 + 2 * (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹) :=
    odd_branch_smaller_prime_recip_bound m q1 q2 hm hsqm hne hle hMfac hsplit
  exact odd_branch_q1_sq_lt_m_core m q1 hsqm hcard hbound
-- simp.AI include end: odd_branch_q1_sq_lt_m

theorem odd_branch_u_gt_two (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    (2 : ℚ) < ∑ r ∈ m.primeFactors, (r : ℚ)⁻¹ := by
  have hu := odd_branch_u_exact m q1 q2 hm hsqm hMfac hsplit
  have hlt := odd_branch_q1_sq_lt_m m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hle hMfac hsplit
  have hmpos : (0 : ℚ) < (m : ℚ) := by
    have h0 : 0 < m := by omega
    exact_mod_cast h0
  have hq1ne2 : q1 ≠ 2 := by
    intro heq
    rw [heq] at hodd1
    norm_num at hodd1
  have hq1ge3 : (3 : ℕ) ≤ q1 := by
    have h2 := hq1.two_le
    omega
  have hq1ge3q : (3 : ℚ) ≤ (q1 : ℚ) := by exact_mod_cast hq1ge3
  have hsq : ((q1 : ℚ) ^ 2) < (m : ℚ) := by exact_mod_cast hlt
  have hfrac : (q1 : ℚ) ^ 2 / (2 * (m : ℚ)) < 1 / 2 := by
    have hpos : (0 : ℚ) < 2 * (m : ℚ) := by positivity
    rw [div_lt_iff₀ hpos]
    nlinarith [hsq]
  linarith [hu, hfrac, hq1ge3q]
-- simp.AI include end: odd_branch_u_gt_two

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

-- simp.AI include begin: sum_inv_le_card_fiftyfive_seven sha256=81dbc89679b67fb91a2e5020177fe861246fc0acbb8318c68559a6240ff2009b
set_option maxRecDepth 20000

theorem nth_of_count_aux (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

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
-- simp.AI include end: sum_inv_le_card_fiftyfive_seven

theorem odd_branch_card_ge_fiftysix (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    56 ≤ m.primeFactors.card := by
  by_contra hcon
  have hcard55 : m.primeFactors.card ≤ 55 := by omega
  have hu2 := odd_branch_u_gt_two m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hle hMfac hsplit
  have hodd : ∀ p ∈ m.primeFactors, 3 ≤ p :=
    (odd_branch_card_ge_nine_odd_r m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hMfac hsplit).2
  have hS7 : ∀ q ∈ m.primeFactors.filter (fun q => 7 ≤ q), Nat.Prime q ∧ 7 ≤ q := by
    intro q hq
    rw [Finset.mem_filter] at hq
    exact ⟨Nat.prime_of_mem_primeFactors hq.1, hq.2⟩
  have hScard : (m.primeFactors.filter (fun q => 7 ≤ q)).card ≤ 55 :=
    le_trans (Finset.card_filter_le _ _) hcard55
  have hSsum := sum_inv_le_card_fiftyfive_seven _ hS7 hScard
  have hcomp : ∑ q ∈ m.primeFactors.filter (fun q => ¬ 7 ≤ q), (q : ℚ)⁻¹ ≤ 1 / 3 + 1 / 5 := by
    have hsub : m.primeFactors.filter (fun q => ¬ 7 ≤ q) ⊆ ({3, 5} : Finset ℕ) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hqT, hq7⟩ := hq
      have hp := Nat.prime_of_mem_primeFactors hqT
      have h3 := hodd q hqT
      have hlt : q < 7 := by omega
      have hc : q = 3 ∨ q = 5 := by
        interval_cases q
        · left; rfl
        · exact absurd hp (by decide)
        · right; rfl
        · exact absurd hp (by decide)
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact hc
    have hsum : ∑ q ∈ m.primeFactors.filter (fun q => ¬ 7 ≤ q), (q : ℚ)⁻¹
        ≤ ∑ q ∈ ({3, 5} : Finset ℕ), (q : ℚ)⁻¹ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro x _ _
      exact inv_nonneg.mpr (Nat.cast_nonneg x)
    have hpair : (∑ q ∈ ({3, 5} : Finset ℕ), (q : ℚ)⁻¹) = 1 / 3 + 1 / 5 := by
      have hne35 : (3 : ℕ) ≠ 5 := by norm_num
      rw [Finset.sum_pair hne35]
      norm_num
    rw [hpair] at hsum
    exact hsum
  have hupper : ∑ q ∈ m.primeFactors, (q : ℚ)⁻¹ < 3000 / 3103 + (1 / 3 + 1 / 5) := by
    have hsplitf := Finset.sum_filter_add_sum_filter_not m.primeFactors (fun q => 7 ≤ q)
      (f := fun q : ℕ => (q : ℚ)⁻¹)
    rw [← hsplitf]
    linarith [hSsum, hcomp]
  have hnum : (3000 : ℚ) / 3103 + (1 / 3 + 1 / 5) < 2 := by norm_num
  linarith [hu2, hupper, hnum]
-- simp.AI include end: odd_branch_card_ge_fiftysix

-- simp.AI include begin: odd_branch_q1_lt_card_third sha256=17ffb401300dc2a731de2c0b32aed273a30ab9a558b004c190e7dce27d75fb3e
-- card-third bound sink

-- simp.AI include begin: odd_branch_u_window sha256=8a047f8cd7d4c9f6ba794c9358e654f2ff44a02523cadffe0921ef3572f29a56
-- window sink

-- simp.AI include begin: odd_branch_q1_sq_lt_m sha256=9f98d1c744df1417e74d80cc2638bb68f395678995986063b3b95a38f8f81737
-- branch envelope sink: includes below provide supporting declarations

-- simp.AI include begin: odd_branch_q1_sq_lt_m_core sha256=ec6029c87c11f5b00e598154fbc29b5ac3312607390d29f027d0ea8719eb414f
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
-- simp.AI include end: odd_branch_quad_identity

theorem odd_branch_u_window (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    (q1 : ℚ) - 1 < (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹) ∧
    (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹) < (q1 : ℚ) - 1 / 2 := by
  set u : ℚ := ∑ r ∈ m.primeFactors, (r : ℚ)⁻¹ with hu
  have hm0 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hsq : q1 ^ 2 < m :=
    odd_branch_q1_sq_lt_m m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hle hMfac hsplit
  have hquad : q1 ^ 2 + 2 * (∑ r ∈ m.primeFactors, m / r) = m * (2 * q1 - 1) :=
    odd_branch_quad_identity m q1 q2 hMfac hsplit
  have hsum : u = ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) / (m : ℚ) := by
    rw [hu]; exact inv_sum_eq_div m hm hsqm
  have hq1ge : 2 ≤ q1 := hq1.two_le
  have hR : ((m * (2 * q1 - 1) : ℕ) : ℚ) = (m : ℚ) * (2 * (q1 : ℚ) - 1) := by
    rw [Nat.cast_mul]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * q1)]
    push_cast
    ring
  have hL : ((q1 ^ 2 + 2 * (∑ r ∈ m.primeFactors, m / r) : ℕ) : ℚ)
      = (q1 : ℚ) ^ 2 + 2 * (((∑ r ∈ m.primeFactors, m / r : ℕ)) : ℚ) := by
    push_cast
    ring
  have hcast : (q1 : ℚ) ^ 2 + 2 * (((∑ r ∈ m.primeFactors, m / r : ℕ)) : ℚ)
      = (m : ℚ) * (2 * (q1 : ℚ) - 1) := by
    rw [← hL, hquad, hR]
  have huD : u * (m : ℚ) = ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) := by
    rw [hsum]
    exact div_mul_cancel₀ _ (ne_of_gt hm0)
  have hqsq : (q1 : ℚ) ^ 2 = (m : ℚ) * (2 * (q1 : ℚ) - 1 - 2 * u) := by
    have h := hcast
    rw [← huD] at h
    nlinarith [h]
  have hq1q : (2 : ℚ) ≤ (q1 : ℚ) := by exact_mod_cast hq1ge
  have hXpos : 0 < 2 * (q1 : ℚ) - 1 - 2 * u := by
    have hqpos : (0 : ℚ) < (q1 : ℚ) ^ 2 := by nlinarith [hq1q]
    rcases lt_trichotomy (2 * (q1 : ℚ) - 1 - 2 * u) 0 with h | h | h
    · have hmul : (m : ℚ) * (2 * (q1 : ℚ) - 1 - 2 * u) < 0 :=
        mul_neg_of_pos_of_neg hm0 h
      rw [← hqsq] at hmul
      linarith
    · rw [h, mul_zero] at hqsq
      linarith
    · exact h
  have hXlt : 2 * (q1 : ℚ) - 1 - 2 * u < 1 := by
    have hsqc : (q1 : ℚ) ^ 2 < (m : ℚ) := by exact_mod_cast hsq
    rcases lt_trichotomy (2 * (q1 : ℚ) - 1 - 2 * u) 1 with h | h | h
    · exact h
    · rw [h, mul_one] at hqsq
      linarith
    · have hmul : (m : ℚ) < (m : ℚ) * (2 * (q1 : ℚ) - 1 - 2 * u) := by
        have hlt := mul_lt_mul_of_pos_left h hm0
        simpa using hlt
      linarith
  constructor
  · linarith [hXlt]
  · linarith [hXpos]
-- simp.AI include end: odd_branch_u_window

theorem odd_branch_q1_lt_card_third (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    (q1 : ℚ) < (m.primeFactors.card : ℚ) / 3 + 1 := by
  have hwin := odd_branch_u_window m q1 q2 hm hsqm hq1 hq2 hodd1 hodd2 hne hle hMfac hsplit
  have hlo : (q1 : ℚ) - 1 < (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹) := hwin.1
  have hm2 : ¬ (2 ∣ m) := by
    rintro ⟨t, ht⟩
    obtain ⟨a, ha⟩ := hodd1
    obtain ⟨b, hb⟩ := hodd2
    have h1 : q1 * q2 = (2 * a + 1) * (2 * b + 1) := by rw [ha, hb]
    have h2 : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
    have h3 : 2 * (2 * a * b + a + b) + 1
        = 2 * (t + (∑ r ∈ m.primeFactors, m / r)) := by
      rw [← h2, ← h1, hsplit, ht]
      ring
    omega
  have h3ge : ∀ r ∈ m.primeFactors, (3 : ℚ) ≤ (r : ℚ) := by
    intro r hr
    have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    have hdv : r ∣ m := (Nat.mem_primeFactors.mp hr).2.1
    have hne2 : r ≠ 2 := by
      intro h
      exact hm2 (h ▸ hdv)
    have hge : 2 ≤ r := hpr.two_le
    have hgt : 3 ≤ r := by omega
    exact_mod_cast hgt
  have hstep : ∀ r ∈ m.primeFactors, (r : ℚ)⁻¹ ≤ (1 : ℚ) / 3 := by
    intro r hr
    have h3r : (3 : ℚ) ≤ (r : ℚ) := h3ge r hr
    have hpos : (0 : ℚ) < (3 : ℚ) := by norm_num
    have hle := one_div_le_one_div_of_le hpos h3r
    simpa using hle
  have hsum_le : (∑ r ∈ m.primeFactors, (r : ℚ)⁻¹)
      ≤ (m.primeFactors.card : ℚ) / 3 := by
    calc ∑ r ∈ m.primeFactors, (r : ℚ)⁻¹
        ≤ ∑ r ∈ m.primeFactors, ((1 : ℚ) / 3) := Finset.sum_le_sum hstep
      _ = (m.primeFactors.card : ℚ) / 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  linarith
-- simp.AI include end: odd_branch_q1_lt_card_third

theorem ub_sq_lt_three_mul_two_pow (k : ℕ) (hk : 12 ≤ k) : k ^ 2 < 3 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk12 : 12 ≤ k := hk
    have hstep : (k + 1) ^ 2 < 2 * k ^ 2 := by nlinarith [hk12]
    have hpow : 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by rw [pow_succ]; ring
    rw [hpow]
    nlinarith [ih, hstep]

theorem odd_branch_u_ge_card_ratio (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2)
    (hne : q1 ≠ q2) (hle : q1 ≤ q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    (m.primeFactors.card : ℚ) * ((q1 : ℚ) - 1) < (∑ r ∈ m.primeFactors, m / r : ℕ) := by
  have hcard : 56 ≤ m.primeFactors.card :=
    odd_branch_card_ge_fiftysix m q1 q2 hm hsq hq1 hq2 hodd1 hodd2 hne hle hMfac hsplit
  have hq1card : (q1 : ℚ) < (m.primeFactors.card : ℚ) / 3 + 1 :=
    odd_branch_q1_lt_card_third m q1 q2 hm hsq hq1 hq2 hodd1 hodd2 hne hle hMfac hsplit
  have hMfac' : (q1 : ℚ) + (q2 : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hMfac
  have hq2' : (q2 : ℚ) = 2 * (m : ℚ) - (q1 : ℚ) := by linarith
  have hsplit' : (q1 : ℚ) * (q2 : ℚ)
      = (m : ℚ) + 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) := by exact_mod_cast hsplit
  have hS : ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ)
      = (q1 : ℚ) * (m : ℚ) - (m : ℚ) / 2 - (q1 : ℚ) ^ 2 / 2 := by
    have h := hsplit'
    rw [hq2'] at h
    nlinarith [h]
  have hmpos : (0 : ℚ) < (m : ℚ) := by
    have h2m : (2 : ℕ) ≤ m := hm
    exact_mod_cast (by omega : (0 : ℕ) < m)
  have hcardQ : (56 : ℚ) ≤ (m.primeFactors.card : ℚ) := by exact_mod_cast hcard
  have hq1ge3 : 3 ≤ q1 := by
    have h2 := hq1.two_le
    have hne2 : q1 ≠ 2 := by
      intro h
      rw [h] at hodd1
      norm_num at hodd1
    omega
  have hq1ge3Q : (3 : ℚ) ≤ (q1 : ℚ) := by exact_mod_cast hq1ge3
  have hcardbig : (m.primeFactors.card : ℚ) / 3 + 1 < (m.primeFactors.card : ℚ) := by linarith
  have hq1lt : (q1 : ℚ) < (m.primeFactors.card : ℚ) := lt_trans hq1card hcardbig
  have hcpos : (0 : ℚ) < (m.primeFactors.card : ℚ) := by linarith
  have hq1sq : (q1 : ℚ) ^ 2 < (m.primeFactors.card : ℚ) ^ 2 := by
    nlinarith [hq1lt, hq1ge3Q, hcpos]
  have hL : (m.primeFactors.card : ℚ) * ((q1 : ℚ) - 1)
      < (m.primeFactors.card : ℚ) ^ 2 / 3 := by
    have hstep : (q1 : ℚ) - 1 < (m.primeFactors.card : ℚ) / 3 := by linarith
    have hmul := mul_lt_mul_of_pos_left hstep hcpos
    have heq : (m.primeFactors.card : ℚ) * ((m.primeFactors.card : ℚ) / 3)
        = (m.primeFactors.card : ℚ) ^ 2 / 3 := by ring
    rw [heq] at hmul
    exact hmul
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hle2 : (∏ p ∈ m.primeFactors, (2 : ℕ)) ≤ ∏ p ∈ m.primeFactors, p := by
    apply Finset.prod_le_prod
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).two_le
  have hpow : 2 ^ m.primeFactors.card ≤ m := by
    calc 2 ^ m.primeFactors.card = ∏ p ∈ m.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p := hle2
      _ = m := hprod
  have hpowQ : (2 : ℚ) ^ m.primeFactors.card ≤ (m : ℚ) := by
    have h' : ((2 ^ m.primeFactors.card : ℕ) : ℚ) ≤ ((m : ℕ) : ℚ) := by exact_mod_cast hpow
    push_cast at h'
    exact h'
  have hsqnat := ub_sq_lt_three_mul_two_pow m.primeFactors.card (by omega)
  have hsqc : (m.primeFactors.card : ℚ) ^ 2 < 3 * (2 : ℚ) ^ m.primeFactors.card := by
    have h' : ((m.primeFactors.card ^ 2 : ℕ) : ℚ) < ((3 * 2 ^ m.primeFactors.card : ℕ) : ℚ) := by
      exact_mod_cast hsqnat
    push_cast at h'
    exact h'
  have h3m : (m.primeFactors.card : ℚ) ^ 2 < 3 * (m : ℚ) := by nlinarith [hsqc, hpowQ]
  have h2 : (5 * (m : ℚ) - (m.primeFactors.card : ℚ) ^ 2) / 2
      > (m.primeFactors.card : ℚ) ^ 2 / 3 := by linarith
  have h1 : (q1 : ℚ) * (m : ℚ) - (m : ℚ) / 2 - (q1 : ℚ) ^ 2 / 2
      > (5 * (m : ℚ) - (m.primeFactors.card : ℚ) ^ 2) / 2 := by
    have hfac : (6 - 2 * (q1 : ℚ)) ≤ 0 := by linarith [hq1ge3Q]
    have hmul : (m : ℚ) * (6 - 2 * (q1 : ℚ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hmpos.le hfac
    nlinarith [hq1sq, hmul]
  linarith [hL, h1, h2, hS]
