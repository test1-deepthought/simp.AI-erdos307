import Mathlib

-- deps

-- simp.AI include begin: cycle_card_le_six_excess_bound sha256=0509e8f52b5156e3eaa82d0c9721ea7e5cb91a345e93615a73fec9480e07e486
-- deps

-- simp.AI include begin: cycle_prime_factor_recip_bound sha256=11af6a25ef0368ddc52dd4b640474e047e74526428195f470348c0645ceb9e19
-- deps

-- simp.AI include begin: cycle_prime_partner_recip_dichotomy sha256=375b6a2f9a3ffbcf75b66e7618bee025367b705c9372b07310930770ce6943d4
-- deps

-- simp.AI include begin: cycle_prime_partner_dichotomy sha256=d35f34d6e120cdf7dc4b91e82a941e15d3c89853b428f1ea2cc90b917c8fd3fb
-- deps

-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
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

theorem cycle_congruence_mod_prime (M N p : ℕ) (hM : Squarefree M)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q) (hp : p ∈ M.primeFactors) :
    N % p = (M / p) % p := by
  rw [hMN]
  exact sum_div_mod_prime_of_mem_primeFactors M p hM hp
-- simp.AI include end: cycle_congruence_mod_prime
theorem cycle_prime_partner_dichotomy (M N q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqN : Squarefree N) (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hq : q ∈ N.primeFactors) : N / q + q ≤ M ∨ M + q ≤ N / q := by
  have hmod : M % q = (N / q) % q := cycle_congruence_mod_prime N M q hsqN hNM.symm hq
  have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hNq : N = q * (N / q) := (Nat.mul_div_cancel' hqdvd).symm
  have hne : M ≠ N / q := by
    intro h
    have hMdvd : M ∣ N := ⟨q, by rw [hNq, h, mul_comm]⟩
    have h1 : M = 1 := hcop.eq_one_of_dvd hMdvd
    omega
  rcases lt_or_ge M (N / q) with hlt | hge
  · have hd : q ∣ N / q - M := (Nat.modEq_iff_dvd' hlt.le).mp hmod
    have hpos : 0 < N / q - M := by omega
    have := Nat.le_of_dvd hpos hd
    exact Or.inr (by omega)
  · have hd : q ∣ M - N / q := (Nat.modEq_iff_dvd' hge).mp hmod.symm
    rcases Nat.eq_or_lt_of_le hge with heq | hlt'
    · exact absurd heq.symm hne
    · have hpos : 0 < M - N / q := by omega
      have := Nat.le_of_dvd hpos hd
      exact Or.inl (by omega)
-- simp.AI include end: cycle_prime_partner_dichotomy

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
theorem cycle_prime_partner_recip_dichotomy (M N q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hq : q ∈ N.primeFactors) : N / q + q ≤ M ∨ (q : ℚ) ≤ ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
  rcases cycle_prime_partner_dichotomy M N q hM hN hcop hsqN hNM hq with h1 | h2
  · exact Or.inl h1
  · right
    have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hNq : N = q * (N / q) := (Nat.mul_div_cancel' hqdvd).symm
    have hge : q * M ≤ N := by
      rw [hNq]
      exact Nat.mul_le_mul_left q (by omega)
    have hinv := inv_sum_eq_div M hM hsqM
    have hsum : ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) = (N : ℚ) := by exact_mod_cast hMN
    rw [hinv, hsum]
    have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
    rw [le_div_iff₀ hMpos]
    exact_mod_cast hge
-- simp.AI include end: cycle_prime_partner_recip_dichotomy
theorem cycle_prime_factor_recip_bound (M N q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ r ∈ N.primeFactors, N / r) = M) (hq : q ∈ N.primeFactors) (hS : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 2) : N / q + q ≤ M := by
  rcases cycle_prime_partner_recip_dichotomy M N q hM hN hcop hsqM hsqN hMN hNM hq with h1 | h2
  · exact h1
  · exfalso
    have hq2 : (2 : ℚ) ≤ (q : ℚ) := by
      have hp : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
      exact_mod_cast hp
    linarith
-- simp.AI include end: cycle_prime_factor_recip_bound

-- simp.AI include begin: excess_card_le_six_recip_lt_two sha256=d5b4fe9300e4bcd26fc8f3cfa35ca278f15e7c59e8d4f1ea21a9a5a100a86629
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
theorem excess_card_le_six_recip_lt_two (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hS : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹)
    (hcard : M.primeFactors.card ≤ 6) :
    ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 2 := by
  set n := M.primeFactors.card with hn
  have hbound : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range n, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ :=
    sum_inv_le_nth Nat.Prime Nat.infinite_setOf_prime (fun x hx => Nat.Prime.pos hx)
      n M.primeFactors rfl (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hle6 : n ≤ 6 := hcard
  have hmono : ∑ i ∈ Finset.range n, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 6, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · intro x hx hx6
      positivity
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, _, _, _⟩, _⟩ := nth_values
  have hval : ∑ i ∈ Finset.range 6, ((Nat.nth Nat.Prime i : ℕ) : ℚ)⁻¹
      = 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 := by
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5]
  have hlt : (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 : ℚ) < 2 := by norm_num
  linarith
-- simp.AI include end: excess_card_le_six_recip_lt_two
theorem cycle_card_le_six_excess_bound (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hex : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) (hcard : M.primeFactors.card ≤ 6) : ∀ q ∈ N.primeFactors, N / q + q ≤ M := by
  intro q hq
  have hS : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 2 :=
    excess_card_le_six_recip_lt_two M hM hsqM hex hcard
  exact cycle_prime_factor_recip_bound M N q hM hN hcop hsqM hsqN hMN hNM hq hS
-- simp.AI include end: cycle_card_le_six_excess_bound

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
theorem cycle_card_le_six_size_squeeze (M N r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N) (hMN : (∑ p ∈ M.primeFactors, M / p) = N) (hNM : (∑ q ∈ N.primeFactors, N / q) = M) (hex : (1 : ℚ) < ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) (hcard : M.primeFactors.card ≤ 6) (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) (hcard2 : 2 ≤ N.primeFactors.card) : r ^ (N.primeFactors.card - 1) + r ≤ M := by
  have hr2 : 2 ≤ r := (Nat.mem_primeFactors.mp hr).1.two_le
  have hk : r ^ N.primeFactors.card ≤ N := by
    have hpow := pow_card_le_prod_aux N.primeFactors r hrmin
    rwa [← prod_primeFactors_squarefree N hsqN] at hpow
  have hmul : r ^ (N.primeFactors.card - 1) * r ≤ N := by
    have hexp : (N.primeFactors.card - 1).succ = N.primeFactors.card := by omega
    calc r ^ (N.primeFactors.card - 1) * r
        = r ^ (N.primeFactors.card - 1).succ := (Nat.pow_succ _ _).symm
      _ = r ^ N.primeFactors.card := by rw [hexp]
      _ ≤ N := hk
  have hle : r ^ (N.primeFactors.card - 1) ≤ N / r :=
    (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr hmul
  have hb : N / r + r ≤ M :=
    cycle_card_le_six_excess_bound M N hM hN hcop hsqM hsqN hMN hNM hex hcard r hr
  omega
