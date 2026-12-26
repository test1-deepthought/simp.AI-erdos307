import Mathlib

-- odd_branch_card_ge_thirteen: dependencies staged below, theorem appended at end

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

-- simp.AI include begin: odd_branch_env12_numeric_lt_two_thirds sha256=0e0b1bb0f73d941cf48bd2df4613c14b422ca89de38ed67de97c533e086ca97b
-- threshold bound for first 12 odd primes

-- simp.AI include begin: odd_branch_env12_numeric_exact sha256=98a58a0b188b8869008a1ba4373180ba1ff88ffbc2fee33a6b6715c1fbc2d95a
-- exact first-12 odd-prime reciprocal sum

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

theorem odd_branch_env12_numeric_exact :
    (∑ i ∈ Finset.range 12,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹)
      = 169941130770676 / 152125131763605 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := nth_values.2
  simp only [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11]
  norm_num
-- simp.AI include end: odd_branch_env12_numeric_exact

theorem odd_branch_env12_numeric_lt_two_thirds :
    (∑ i ∈ Finset.range 12,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) < 6 / 5 := by
  rw [odd_branch_env12_numeric_exact]
  norm_num
-- simp.AI include end: odd_branch_env12_numeric_lt_two_thirds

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

-- simp.AI include begin: odd_branch_m_size_floor_twelve sha256=18600bc73c5b81442cf4fbec08b3229ca01d7fc5061a740e61caf26ead63cf06
/-! ## Size floor for the odd half at the strengthened cardinality floor

`odd_branch_card_ge_twelve` gives `12 ≤ omega(m)` on the odd half `m` of the odd
two-element branch; every prime factor of `m` is odd, hence at least `3`. Squarefreeness
converts the factor count into the product bound `3^12 ≤ m`. -/

theorem odd_branch_m_size_floor_twelve (m : ℕ) (hsqm : Squarefree m)
    (hcard : 12 ≤ m.primeFactors.card)
    (hge : ∀ p ∈ m.primeFactors, 3 ≤ p) : 3 ^ 12 ≤ m := by
  have hprod : ∏ p ∈ m.primeFactors, (3 : ℕ) ≤ ∏ p ∈ m.primeFactors, p := by
    apply Finset.prod_le_prod
    intro p hp
    exact hge p hp
  have hval : ∏ p ∈ m.primeFactors, (3 : ℕ) = 3 ^ m.primeFactors.card := by
    simp
  have hpow : (3 : ℕ) ^ 12 ≤ 3 ^ m.primeFactors.card :=
    Nat.pow_le_pow_right (by norm_num) hcard
  have hN : m = ∏ p ∈ m.primeFactors, p := by
    have hne : m ≠ 0 := hsqm.ne_zero
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hne]
    apply Finset.prod_congr rfl
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.factorization_eq_one_of_squarefree hsqm hpprime hpdvd]
    simp
  have hfinal : 3 ^ 12 ≤ ∏ p ∈ m.primeFactors, p := by
    calc (3 : ℕ) ^ 12 ≤ 3 ^ m.primeFactors.card := hpow
      _ = ∏ p ∈ m.primeFactors, (3 : ℕ) := hval.symm
      _ ≤ ∏ p ∈ m.primeFactors, p := hprod
  rw [hN]
  exact hfinal
-- simp.AI include end: odd_branch_m_size_floor_twelve

theorem odd_branch_card_ge_thirteen (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hodd1 : Odd q1) (hodd2 : Odd q2) (hne : q1 ≠ q2) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) (hcard : 12 ≤ m.primeFactors.card) : 13 ≤ m.primeFactors.card := by
  by_contra hcon
  have hc : m.primeFactors.card = 12 := by omega
  have hqodd : Odd (q1 * q2) := hodd1.mul hodd2
  obtain ⟨t, ht⟩ := hqodd
  have hm2 : m % 2 = 1 := by omega
  have hne2 : ∀ p ∈ m.primeFactors, p ≠ 2 := by
    intro p hp hp2
    subst hp2
    obtain ⟨c, hc2⟩ := Nat.dvd_of_mem_primeFactors hp
    omega
  have hprime : ∀ p ∈ m.primeFactors, Nat.Prime p ∧ p ≠ 2 :=
    fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hne2 p hp⟩
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have henv : ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ ≤
      ∑ i ∈ Finset.range 12, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := by
    refine sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf ?_ 12 m.primeFactors hc hprime
    intro x hx
    exact hx.1.pos
  have hlt : ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ < 6 / 5 :=
    lt_of_le_of_lt henv odd_branch_env12_numeric_lt_two_thirds
  have hex := odd_branch_excess_five_halves m q1 q2 hm hq1 hq2 hodd1 hodd2 hne hMfac hsplit
  have hinv := inv_sum_eq_div m hm hsqm
  have hge : ∀ p ∈ m.primeFactors, 3 ≤ p := by
    intro p hp
    have hp2 := Nat.prime_of_mem_primeFactors hp
    have hne2' := hne2 p hp
    have hle := hp2.two_le
    omega
  have hsize : 3 ^ 12 ≤ m := odd_branch_m_size_floor_twelve m hsqm (by omega) hge
  have hsize' : 3 ^ 12 = 531441 := by norm_num
  rw [hsize'] at hsize
  have h5 : (5 : ℚ) * (m : ℚ) ≤ 2 * ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) + 9 := by
    exact_mod_cast hex
  have hmq : (0 : ℚ) < (m : ℚ) := by
    have h2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hsizeq : (531441 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hsize
  have hlow : (6 : ℚ) / 5 < ((∑ r ∈ m.primeFactors, m / r : ℕ) : ℚ) / (m : ℚ) := by
    rw [lt_div_iff₀ hmq]
    nlinarith [h5, hsizeq]
  rw [← hinv] at hlow
  linarith
