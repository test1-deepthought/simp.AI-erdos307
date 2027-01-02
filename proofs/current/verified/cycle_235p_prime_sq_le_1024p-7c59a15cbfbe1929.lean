import Mathlib

-- simp.AI include begin: cycle_235p_prime_sq_le_sharp sha256=4cd532a9f171659812033ecca7f66b61eb84332fc6370945178a0f873e8508fa
-- simp.AI include begin: cycle_235p_prime_sq_le sha256=5f7af4892f01f06068bef157082909bb4cd5413374a50ce4f33059cf0a6751b5
theorem cycle_235p_per_prime_congruence (p N q : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hNM : (∑ q' ∈ N.primeFactors, N / q') = 30 * p)
    (hq : q ∈ N.primeFactors) : q ∣ 31 * (N / q) + 900 := by
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  set S := ∑ q' ∈ N.primeFactors.erase q, N / q' with hS
  have hsplit : (∑ q' ∈ N.primeFactors, N / q') = N / q + S := by
    rw [hS]
    exact (Finset.add_sum_erase N.primeFactors (fun x => N / x) hq).symm
  have heq : N / q + S = 30 * p := hsplit.symm.trans hNM
  have hSdvd : q ∣ S := by
    rw [hS]
    apply Finset.dvd_sum
    intro q' hq'
    rw [Finset.mem_erase] at hq'
    obtain ⟨hne, hmem⟩ := hq'
    have hq'prime : Nat.Prime q' := Nat.prime_of_mem_primeFactors hmem
    have hq'N : q' ∣ N := Nat.dvd_of_mem_primeFactors hmem
    have hcop : Nat.Coprime q q' := (Nat.coprime_primes hqprime hq'prime).mpr (Ne.symm hne)
    have hmul : q * q' ∣ N := hcop.mul_dvd_of_dvd_of_dvd hqN hq'N
    have hmul' : q' * q ∣ N := by rw [mul_comm q' q]; exact hmul
    exact Nat.dvd_div_of_mul_dvd hmul'
  have hmul_eq : 31 * (N / q) + 900 + 31 * S = 30 * N := by
    have h1 := heq; have h2 := hN; omega
  have hN30 : N ∣ 30 * N := ⟨30, by ring⟩
  have hdvd1 : q ∣ 30 * N := dvd_trans hqN hN30
  have hS31 : S ∣ 31 * S := ⟨31, by ring⟩
  have hdvd2 : q ∣ 31 * S := dvd_trans hSdvd hS31
  have hEq : 30 * N - 31 * S = 31 * (N / q) + 900 := by omega
  have hsub : q ∣ 30 * N - 31 * S := Nat.dvd_sub hdvd1 hdvd2
  rw [hEq] at hsub
  exact hsub

theorem cycle_235p_prime_sq_le (p N q : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hNM : (∑ q' ∈ N.primeFactors, N / q') = 30 * p)
    (hq : q ∈ N.primeFactors) : q ^ 2 ≤ 31 * N + 900 * q := by
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hcong : q ∣ 31 * (N / q) + 900 :=
    cycle_235p_per_prime_congruence p N q hp hp7 hsq hN hNM hq
  have hNpos : 0 < N := by
    have : 7 ≤ p := hp7
    rw [hN]; omega
  have hdivpos : 0 < N / q :=
    Nat.div_pos (Nat.le_of_dvd hNpos hqN) hqprime.pos
  have hpos : 0 < 31 * (N / q) + 900 := by omega
  have hle : q ≤ 31 * (N / q) + 900 := Nat.le_of_dvd hpos hcong
  have hmul : q * q ≤ q * (31 * (N / q) + 900) := Nat.mul_le_mul_left q hle
  have hqeq : q * (N / q) = N := Nat.mul_div_cancel' hqN
  calc q ^ 2 = q * q := by rw [pow_two]
    _ ≤ q * (31 * (N / q) + 900) := hmul
    _ = 31 * (q * (N / q)) + 900 * q := by ring
    _ = 31 * N + 900 * q := by rw [hqeq]
-- simp.AI include end: cycle_235p_prime_sq_le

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

-- simp.AI include begin: seven_pow_card_le_of_primeFactors_ge_seven sha256=ed2458243d333a524ae4550494f19b9fd6db83e4c63f1798de5438968ceadf17
theorem seven_pow_card_le_of_primeFactors_ge_seven (N : ℕ) (hsq : Squarefree N)
    (hge : ∀ r ∈ N.primeFactors, 7 ≤ r) : 7 ^ N.primeFactors.card ≤ N := by
  have hN : N = ∏ p ∈ N.primeFactors, p := prod_primeFactors_squarefree N hsq
  calc 7 ^ N.primeFactors.card
      = ∏ _p ∈ N.primeFactors, (7 : ℕ) := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ N.primeFactors, p :=
        Finset.prod_le_prod (fun p hp => hge p hp)
    _ = N := hN.symm
-- simp.AI include end: seven_pow_card_le_of_primeFactors_ge_seven

theorem cycle_235p_prime_sq_le_sharp (p N q : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hNM : (∑ q' ∈ N.primeFactors, N / q') = 30 * p)
    (hcard : 66 ≤ N.primeFactors.card)
    (hq : q ∈ N.primeFactors) : q ^ 2 ≤ 32 * N := by
  have hge : ∀ r ∈ N.primeFactors, 7 ≤ r :=
    fun r hr => primeFactors_235p_ge_seven p N r hp hp7 hN hr
  have hbase : q ^ 2 ≤ 31 * N + 900 * q :=
    cycle_235p_prime_sq_le p N q hp hp7 hsq hN hNM hq
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqpos : 0 < q := hqprime.pos
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hkey : ∀ s : Finset ℕ, (∀ r ∈ s, 7 ≤ r) → 7 ^ s.card ≤ ∏ r ∈ s, r := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
        intro h
        have h1 : 7 ≤ a := h a (Finset.mem_insert_self a s)
        have h2 : 7 ^ s.card ≤ ∏ r ∈ s, r := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
        have h3 : 7 ^ (insert a s).card = 7 * 7 ^ s.card := by
          rw [Finset.card_insert_of_notMem ha, pow_succ']
        rw [Finset.prod_insert ha, h3]
        exact Nat.mul_le_mul h1 h2
  have hsplit : N = q * ∏ r ∈ N.primeFactors.erase q, r := by
    have hmul : ∏ r ∈ N.primeFactors, r = q * ∏ r ∈ N.primeFactors.erase q, r :=
      (Finset.mul_prod_erase N.primeFactors (fun x => x) hq).symm
    exact (prod_primeFactors_squarefree N hsq).trans hmul
  have hcarderase : (N.primeFactors.erase q).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hq
  have hPge : (7 : ℕ) ^ 65 ≤ ∏ r ∈ N.primeFactors.erase q, r := by
    have h1 : (7 : ℕ) ^ 65 ≤ 7 ^ (N.primeFactors.erase q).card := by
      rw [hcarderase]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans h1 (hkey _ (fun r hr => hge r (Finset.mem_of_mem_erase hr)))
  have h900 : (900 : ℕ) ≤ 7 ^ 65 := by norm_num
  have h900q : 900 * q ≤ N := by
    have step1 : 900 * q ≤ (∏ r ∈ N.primeFactors.erase q, r) * q :=
      Nat.mul_le_mul_right q (le_trans h900 hPge)
    have step2 : (∏ r ∈ N.primeFactors.erase q, r) * q = N := by
      rw [mul_comm]; exact hsplit.symm
    rwa [step2] at step1
  omega
-- simp.AI include end: cycle_235p_prime_sq_le_sharp

-- simp.AI include begin: cycle_235p_card_ge_sixty_six sha256=c76f41572053e0838c6a06083e091b8aa3621f01297257bca058881b3218526a
-- cardinality lower bound after excluding cards 58 through 64

-- simp.AI include begin: cycle_235p_card_ge_fiftyeight sha256=39c0100d4cc7fdf0985178bb979f44755339562d752ae5680d9f49099d5b5032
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

-- simp.AI include begin: cycle_235p_card56_excluded sha256=3ff7351c030ca9702b2887bceb22b7e6c7e0f981912eecb8e7d590ddedc1b84d
-- glue lemma: 235p card-56 cycle yields the reciprocal sum form feeding card56_uniform_no_cycle

-- simp.AI include begin: card56_uniform_no_cycle sha256=1fdfd1857cc0a5ced387a0b5f101836179af6ee28a58fa9aed643cfd640fd0dc
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
open Finset

def A56 : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277}

def LA56 : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277]

theorem LA56_nodup : LA56.Nodup := by decide

theorem A56_eq : A56 = LA56.toFinset := by decide

theorem A56_card : A56.card = 56 := by decide

theorem A56_le277 : ∀ p ∈ A56, p ≤ 277 := by decide

theorem A56_ge7 : ∀ p ∈ A56, 7 ≤ p := by decide

theorem A56_sum_lt97 : (∑ p ∈ A56, (1:ℚ)/p) < 97/100 := by
  have h := List.sum_toFinset (fun p : ℕ => (1:ℚ)/p) LA56_nodup
  rw [A56_eq]
  change (∑ p ∈ LA56.toFinset, (1:ℚ)/p) < 97/100
  rw [h]
  simp only [LA56, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

theorem prime_mem_A56_le280 (b : ℕ) (hb7 : 7 ≤ b) (hb280 : b ≤ 280) (hp : Nat.Prime b) : b ∈ A56 := by
  have h := (by decide : ∀ x ∈ Finset.range 281, Nat.Prime x → 7 ≤ x → x ∈ A56)
  exact h b (Finset.mem_range.mpr (by omega)) hp hb7

theorem card56_uniform_no_cycle (T : Finset ℕ)
    (hprime : ∀ q ∈ T, Nat.Prime q)
    (hge7 : ∀ q ∈ T, 7 ≤ q)
    (hcard : T.card = 56)
    (hsum : (∑ q ∈ T, (1:ℚ)/q) = (30:ℚ)/31 - 900 / (31 * ((T.prod (fun x => x) : ℕ) : ℚ))) : False := by
  set P : ℕ := T.prod (fun x => x) with hPdef
  have hPpos : 0 < P := by
    rw [hPdef]
    exact Finset.prod_pos (fun q hq => by have := hge7 q hq; omega)
  have hPq : (0:ℚ) < (P:ℚ) := by exact_mod_cast hPpos
  have h31notin : (31:ℕ) ∉ T := by
    intro h31T
    have hPS : (P:ℚ) * (∑ q ∈ T, (1:ℚ)/q) = ∑ q ∈ T, ((P / q : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      have hqdiv : q ∣ P := by rw [hPdef]; exact Finset.dvd_prod_of_mem (fun x => x) hq
      have hq0 : (q:ℚ) ≠ 0 := by have := hge7 q hq; exact_mod_cast (by omega : q ≠ 0)
      have hPeq : P = q * (P / q) := by
        rw [mul_comm]; exact (Nat.div_mul_cancel hqdiv).symm
      have hcastq : (P:ℚ) = (q:ℚ) * ((P / q : ℕ) : ℚ) := by
        have h2 := congrArg (fun x : ℕ => (x:ℚ)) hPeq
        push_cast at h2
        exact h2
      rw [hcastq]
      have hr : (q:ℚ) * ((P / q : ℕ) : ℚ) * (1/(q:ℚ))
          = ((P / q : ℕ) : ℚ) * ((q:ℚ)*(1/(q:ℚ))) := by ring
      rw [hr, mul_one_div_cancel hq0, mul_one]
    have hSeq : (∑ q ∈ T, ((P / q : ℕ) : ℚ)) = (30:ℚ)*(P:ℚ)/31 - 900/31 := by
      rw [← hPS, hsum]; field_simp
    let S : ℤ := ∑ q ∈ T, ((P / q : ℕ) : ℤ)
    have hSq : (S:ℚ) = ∑ q ∈ T, ((P / q : ℕ) : ℚ) := by
      simp only [S]; push_cast; rfl
    have h31S : (31:ℤ) * S = 30*(P:ℤ) - 900 := by
      have hq : ((31:ℤ) * S : ℚ) = ((30*(P:ℤ) - 900 : ℤ) : ℚ) := by
        push_cast; rw [hSq, hSeq]; ring
      exact_mod_cast hq
    have h31dvd : (31:ℤ) ∣ (30*(P:ℤ) - 900) := ⟨S, h31S.symm⟩
    have h31dvdP : 31 ∣ P := by rw [hPdef]; exact Finset.dvd_prod_of_mem (fun x => x) h31T
    have h31dvdPZ : (31:ℤ) ∣ (P:ℤ) := by exact_mod_cast h31dvdP
    have h31dvd30P : (31:ℤ) ∣ 30*(P:ℤ) := dvd_mul_of_dvd_right h31dvdPZ 30
    have h31dvd900 : (31:ℤ) ∣ (30*(P:ℤ) - 900) - 30*(P:ℤ) := dvd_sub h31dvd h31dvd30P
    have hneg : (30*(P:ℤ) - 900) - 30*(P:ℤ) = -900 := by ring
    rw [hneg] at h31dvd900
    exact absurd h31dvd900 (by decide)
  have h31A : (31:ℕ) ∈ A56 := by decide
  have h31rem : (31:ℕ) ∈ A56 \ T := Finset.mem_sdiff.mpr ⟨h31A, h31notin⟩
  have hIA : (∑ p ∈ A56, (1:ℚ)/p)
      = (∑ p ∈ A56 ∩ T, (1:ℚ)/p) + (∑ a ∈ A56 \ T, (1:ℚ)/a) := by
    have hdisj : Disjoint (A56 ∩ T) (A56 \ T) := by
      rw [Finset.disjoint_left]; intro x hx hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx).2
    have hU : A56 = (A56 ∩ T) ∪ (A56 \ T) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    conv_lhs => rw [hU]
    rw [Finset.sum_union hdisj]
  have hTB : (∑ q ∈ T, (1:ℚ)/q)
      = (∑ q ∈ A56 ∩ T, (1:ℚ)/q) + (∑ b ∈ T \ A56, (1:ℚ)/b) := by
    have hdisj : Disjoint (A56 ∩ T) (T \ A56) := by
      rw [Finset.disjoint_left]; intro x hx hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx).1
    have hU : T = (A56 ∩ T) ∪ (T \ A56) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    conv_lhs => rw [hU]
    rw [Finset.sum_union hdisj]
  have hdecomp : (∑ p ∈ A56, (1:ℚ)/p) - (∑ a ∈ A56 \ T, (1:ℚ)/a)
      + (∑ b ∈ T \ A56, (1:ℚ)/b) = (∑ q ∈ T, (1:ℚ)/q) := by
    linarith [hIA, hTB]
  have heq : (∑ a ∈ A56 \ T, (1:ℚ)/a) - (∑ b ∈ T \ A56, (1:ℚ)/b)
      = (∑ p ∈ A56, (1:ℚ)/p) - 30/31 + 900/(31*(P:ℚ)) := by
    linarith [hdecomp, hsum]
  set k : ℕ := (A56 \ T).card with hkdef
  have hk1 : 1 ≤ k := by
    rw [hkdef]
    have hpos : 0 < (A56 \ T).card := Finset.card_pos.mpr ⟨31, h31rem⟩
    omega
  have hcardB : (T \ A56).card = k := by
    have hc1 : (A56 \ T).card = 56 - (A56 ∩ T).card := by
      rw [Finset.card_sdiff, A56_card, Finset.inter_comm]
    have hc2 : (T \ A56).card = 56 - (A56 ∩ T).card := by
      rw [Finset.card_sdiff, hcard]
    rw [hc2, hkdef]; exact hc1.symm
  have hSb_upper : (∑ b ∈ T \ A56, (1:ℚ)/b) ≤ (k:ℚ)/281 := by
    have hc : (∑ b ∈ T \ A56, (1:ℚ)/b) ≤ (∑ b ∈ T \ A56, ((1:ℚ)/281)) := by
      apply Finset.sum_le_sum; intro b hb
      have hbT : b ∈ T := (Finset.mem_sdiff.mp hb).1
      have hbnotA : b ∉ A56 := (Finset.mem_sdiff.mp hb).2
      have hbge : 281 ≤ b := by
        by_contra hlt; push_neg at hlt
        exact hbnotA (prime_mem_A56_le280 b (hge7 b hbT) (by omega) (hprime b hbT))
      exact one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 281) (by exact_mod_cast hbge)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hc
    rw [hcardB] at hc
    exact hc
  have hSa_lower : (1:ℚ)/31 + ((k:ℚ)-1)/277 ≤ (∑ a ∈ A56 \ T, (1:ℚ)/a) := by
    have hsplit : (∑ a ∈ A56 \ T, (1:ℚ)/a) = 1/31 + ∑ a ∈ (A56 \ T).erase 31, (1:ℚ)/a := by
      conv_lhs => rw [← Finset.insert_erase h31rem]
      rw [Finset.sum_insert (by simp)]
      ring
    have hRcard : ((A56 \ T).erase 31).card = k - 1 := by
      rw [Finset.card_erase_of_mem h31rem, ← hkdef]
    have hRbound : (∑ a ∈ (A56 \ T).erase 31, (1:ℚ)/a) ≥ (((A56 \ T).erase 31).card : ℚ)/277 := by
      have hc : (∑ a ∈ (A56 \ T).erase 31, ((1:ℚ)/277)) ≤ (∑ a ∈ (A56 \ T).erase 31, (1:ℚ)/a) := by
        apply Finset.sum_le_sum; intro a ha
        have haA : a ∈ A56 := (Finset.mem_sdiff.mp (Finset.mem_erase.mp ha).2).1
        have hpos : (0:ℚ) < (a:ℚ) := by have := A56_ge7 a haA; exact_mod_cast (by omega : 0 < a)
        exact one_div_le_one_div_of_le hpos (by exact_mod_cast A56_le277 a haA)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hc
      exact hc
    rw [hsplit]
    have hRcardq : (((A56 \ T).erase 31).card : ℚ) = (k:ℚ) - 1 := by
      rw [hRcard]; simpa using Nat.cast_sub hk1
    rw [← hRcardq]
    linarith [hRbound]
  have hprod_ge : 7 ^ 56 ≤ P := by
    rw [hPdef]
    have h2 : T.prod (fun _ : ℕ => 7) = 7 ^ 56 := by rw [Finset.prod_const, hcard]
    rw [← h2]
    apply Finset.prod_le_prod
    intro x hx; exact hge7 x hx
  have hcorr : (900:ℚ)/(31*(P:ℚ)) < 1/1000 := by
    have hPge : (7^56 : ℚ) ≤ (P:ℚ) := by exact_mod_cast hprod_ge
    have hpos : (0:ℚ) < 31*(P:ℚ) := mul_pos (by norm_num) hPq
    rw [div_lt_iff₀ hpos]
    linarith [hPge, (by norm_num : (900:ℚ) < (1:ℚ)/1000 * 31 * (7:ℚ)^56)]
  have h_lt : (∑ a ∈ A56 \ T, (1:ℚ)/a) - (∑ b ∈ T \ A56, (1:ℚ)/b) < 97/100 - 30/31 + 1/1000 := by
    rw [heq]; linarith [A56_sum_lt97, hcorr]
  have h_ge : (246:ℚ)/8587 ≤ (∑ a ∈ A56 \ T, (1:ℚ)/a) - (∑ b ∈ T \ A56, (1:ℚ)/b) := by
    have h1 : (1:ℚ)/31 + ((k:ℚ)-1)/277 - (k:ℚ)/281 ≤ (∑ a ∈ A56 \ T, (1:ℚ)/a) - (∑ b ∈ T \ A56, (1:ℚ)/b) := by
      linarith [hSa_lower, hSb_upper]
    have harith : (246:ℚ)/8587 ≤ (1:ℚ)/31 + ((k:ℚ)-1)/277 - (k:ℚ)/281 := by
      have hkeq : (1:ℚ)/31 + ((k:ℚ)-1)/277 - (k:ℚ)/281 = 246/8587 + (k:ℚ)*(4/(277*281)) := by
        field_simp; ring
      rw [hkeq]
      have hk0 : (0:ℚ) ≤ (k:ℚ) := by exact_mod_cast Nat.zero_le k
      have hge0 : (0:ℚ) ≤ (k:ℚ)*(4/(277*281)) := by
        apply mul_nonneg hk0; norm_num
      linarith
    linarith [h1, harith]
  have hn : (97:ℚ)/100 - 30/31 + 1/1000 < 246/8587 := by norm_num
  linarith [h_lt, h_ge, hn]
-- simp.AI include end: card56_uniform_no_cycle

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem cycle_235p_card56_excluded (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hcard : N.primeFactors.card = 56)
    (hge7 : ∀ q ∈ N.primeFactors, 7 ≤ q) : False := by
  have hNpos : 0 < N := by omega
  have hprime : ∀ q ∈ N.primeFactors, Nat.Prime q :=
    fun q hq => Nat.prime_of_mem_primeFactors hq
  have hprod : N.primeFactors.prod (fun x => x) = N :=
    (prod_primeFactors_squarefree N hsq).symm
  have hsum30 : (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℚ)) = (30 * p : ℚ) := by
    exact_mod_cast hderiv
  have hLHS : (∑ q ∈ N.primeFactors, (1:ℚ)/q) = (30 * p : ℚ) / (N : ℚ) := by
    have hq : ∀ q ∈ N.primeFactors, (1:ℚ)/q = ((N / q : ℕ) : ℚ) / (N : ℚ) := by
      intro q hqq
      have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hqq
      have hqeq : N = q * (N / q) := by
        rw [mul_comm q (N / q)]
        exact (Nat.div_mul_cancel hdvd).symm
      have hcastq : (N : ℚ) = (q : ℚ) * ((N / q : ℕ) : ℚ) := by
        have := congrArg (fun x : ℕ => (x : ℚ)) hqeq
        push_cast at this
        exact this
      have hbne : ((N / q : ℕ) : ℚ) ≠ 0 := by
        have hle : q ≤ N := Nat.le_of_dvd hNpos hdvd
        have hpos : 0 < N / q := Nat.div_pos hle (Nat.Prime.pos (hprime q hqq))
        exact_mod_cast hpos.ne'
      rw [hcastq, mul_comm (q:ℚ) ((N / q : ℕ) : ℚ), ← div_div, div_self hbne]
    rw [Finset.sum_congr rfl hq, ← Finset.sum_div, hsum30]
  have hsum : (∑ q ∈ N.primeFactors, (1:ℚ)/q)
      = (30:ℚ)/31 - 900 / (31 * ((N.primeFactors.prod (fun x => x) : ℕ) : ℚ)) := by
    rw [hprod, hLHS, hN]
    push_cast
    field_simp
    ring
  exact card56_uniform_no_cycle N.primeFactors hprime hge7 hcard hsum
-- simp.AI include end: cycle_235p_card56_excluded

theorem cycle_235p_card_ge_fiftyeight (p N : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : ∑ q ∈ N.primeFactors, N / q = 30 * p) :
    58 ≤ N.primeFactors.card := by
  by_contra hlt
  have h56 := cycle_235p_card_ge_fiftysix p N hp hp7 hsq hN hderiv
  have heven := cycle_235p_card_even p N hp hp7 hN hderiv
  have hge7 : ∀ q ∈ N.primeFactors, 7 ≤ q :=
    fun q hq => primeFactors_235p_ge_seven p N q hp hp7 hN hq
  have hle : N.primeFactors.card ≤ 57 := by omega
  have hcard : N.primeFactors.card = 56 := by
    rcases heven with ⟨m, hm⟩
    omega
  exact cycle_235p_card56_excluded p N hp hp7 hsq hN hderiv hcard hge7
-- simp.AI include end: cycle_235p_card_ge_fiftyeight

-- simp.AI include begin: cycle_235p_card_even sha256=c6a9940d63de23190c27a020667c0f158dafd6f3567b3eadfc8e3d17c679c9c3
-- simp.AI include begin: odd_sum_div_odd_iff_card sha256=6f73e33a36ad96d2a3a50840c1b8452ad31f362b77a49ed1862889144d75750e
-- simp.AI include end: cycle_235p_card_even

-- simp.AI include begin: cycle_235p_card_le_63_excluded sha256=dc4d9e875902085f5fa17b968be58f3ebb89bcd13ab8ec1e9d98346e7594d298
def AW56 : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277}

def LW56 : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277]

theorem LW56_nodup : LW56.Nodup := by decide

theorem AW56_eq : AW56 = LW56.toFinset := by decide

theorem AW56_card : AW56.card = 56 := by decide

theorem AW56_le277 : ∀ p ∈ AW56, p ≤ 277 := by decide

theorem AW56_ge7 : ∀ p ∈ AW56, 7 ≤ p := by decide

theorem AW56_sum_lt97 : (∑ p ∈ AW56, (1:ℚ)/p) < 97/100 := by
  have h := List.sum_toFinset (fun p : ℕ => (1:ℚ)/p) LW56_nodup
  rw [AW56_eq]
  change (∑ p ∈ LW56.toFinset, (1:ℚ)/p) < 97/100
  rw [h]
  simp only [LW56, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

theorem prime_mem_AW56_le280 (b : ℕ) (hb7 : 7 ≤ b) (hb280 : b ≤ 280) (hp : Nat.Prime b) : b ∈ AW56 := by
  have h := (by decide : ∀ x ∈ Finset.range 281, Nat.Prime x → 7 ≤ x → x ∈ AW56)
  exact h b (Finset.mem_range.mpr (by omega)) hp hb7

theorem card_le_63_no_235p_sum (T : Finset ℕ)
    (hprime : ∀ q ∈ T, Nat.Prime q)
    (hge7 : ∀ q ∈ T, 7 ≤ q)
    (hcard6 : 6 ≤ T.card)
    (hcard63 : T.card ≤ 63)
    (hsum : (∑ q ∈ T, (1:ℚ)/q) = (30:ℚ)/31 - 900 / (31 * ((T.prod (fun x => x) : ℕ) : ℚ))) : False := by
  set P : ℕ := T.prod (fun x => x) with hPdef
  have hPpos : 0 < P := by
    rw [hPdef]
    exact Finset.prod_pos (fun q hq => by have := hge7 q hq; omega)
  have hPq : (0:ℚ) < (P:ℚ) := by exact_mod_cast hPpos
  have h31notin : (31:ℕ) ∉ T := by
    intro h31T
    have hPS : (P:ℚ) * (∑ q ∈ T, (1:ℚ)/q) = ∑ q ∈ T, ((P / q : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      have hqdiv : q ∣ P := by rw [hPdef]; exact Finset.dvd_prod_of_mem (fun x => x) hq
      have hq0 : (q:ℚ) ≠ 0 := by have := hge7 q hq; exact_mod_cast (by omega : q ≠ 0)
      have hPeq : P = q * (P / q) := by
        rw [mul_comm]; exact (Nat.div_mul_cancel hqdiv).symm
      have hcastq : (P:ℚ) = (q:ℚ) * ((P / q : ℕ) : ℚ) := by
        have h2 := congrArg (fun x : ℕ => (x:ℚ)) hPeq
        push_cast at h2
        exact h2
      rw [hcastq]
      have hr : (q:ℚ) * ((P / q : ℕ) : ℚ) * (1/(q:ℚ))
          = ((P / q : ℕ) : ℚ) * ((q:ℚ)*(1/(q:ℚ))) := by ring
      rw [hr, mul_one_div_cancel hq0, mul_one]
    have hSeq : (∑ q ∈ T, ((P / q : ℕ) : ℚ)) = (30:ℚ)*(P:ℚ)/31 - 900/31 := by
      rw [← hPS, hsum]; field_simp
    let S : ℤ := ∑ q ∈ T, ((P / q : ℕ) : ℤ)
    have hSq : (S:ℚ) = ∑ q ∈ T, ((P / q : ℕ) : ℚ) := by
      simp only [S]; push_cast; rfl
    have h31S : (31:ℤ) * S = 30*(P:ℤ) - 900 := by
      have hq : ((31:ℤ) * S : ℚ) = ((30*(P:ℤ) - 900 : ℤ) : ℚ) := by
        push_cast; rw [hSq, hSeq]; ring
      exact_mod_cast hq
    have h31dvd : (31:ℤ) ∣ (30*(P:ℤ) - 900) := ⟨S, h31S.symm⟩
    have h31dvdP : 31 ∣ P := by rw [hPdef]; exact Finset.dvd_prod_of_mem (fun x => x) h31T
    have h31dvdPZ : (31:ℤ) ∣ (P:ℤ) := by exact_mod_cast h31dvdP
    have h31dvd30P : (31:ℤ) ∣ 30*(P:ℤ) := dvd_mul_of_dvd_right h31dvdPZ 30
    have h31dvd900 : (31:ℤ) ∣ (30*(P:ℤ) - 900) - 30*(P:ℤ) := dvd_sub h31dvd h31dvd30P
    have hneg : (30*(P:ℤ) - 900) - 30*(P:ℤ) = -900 := by ring
    rw [hneg] at h31dvd900
    exact absurd h31dvd900 (by decide)
  have h31A : (31:ℕ) ∈ AW56 := by decide
  have h31rem : (31:ℕ) ∈ AW56 \ T := Finset.mem_sdiff.mpr ⟨h31A, h31notin⟩
  have hIA : (∑ p ∈ AW56, (1:ℚ)/p)
      = (∑ p ∈ AW56 ∩ T, (1:ℚ)/p) + (∑ a ∈ AW56 \ T, (1:ℚ)/a) := by
    have hdisj : Disjoint (AW56 ∩ T) (AW56 \ T) := by
      rw [Finset.disjoint_left]; intro x hx hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx).2
    have hU : AW56 = (AW56 ∩ T) ∪ (AW56 \ T) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    conv_lhs => rw [hU]
    rw [Finset.sum_union hdisj]
  have hTB : (∑ q ∈ T, (1:ℚ)/q)
      = (∑ q ∈ AW56 ∩ T, (1:ℚ)/q) + (∑ b ∈ T \ AW56, (1:ℚ)/b) := by
    have hdisj : Disjoint (AW56 ∩ T) (T \ AW56) := by
      rw [Finset.disjoint_left]; intro x hx hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx).1
    have hU : T = (AW56 ∩ T) ∪ (T \ AW56) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    conv_lhs => rw [hU]
    rw [Finset.sum_union hdisj]
  have hdecomp : (∑ p ∈ AW56, (1:ℚ)/p) - (∑ a ∈ AW56 \ T, (1:ℚ)/a)
      + (∑ b ∈ T \ AW56, (1:ℚ)/b) = (∑ q ∈ T, (1:ℚ)/q) := by
    linarith [hIA, hTB]
  have heq : (∑ a ∈ AW56 \ T, (1:ℚ)/a) - (∑ b ∈ T \ AW56, (1:ℚ)/b)
      = (∑ p ∈ AW56, (1:ℚ)/p) - 30/31 + 900/(31*(P:ℚ)) := by
    linarith [hdecomp, hsum]
  set k : ℕ := (AW56 \ T).card with hkdef
  have hk1 : 1 ≤ k := by
    rw [hkdef]
    have hpos : 0 < (AW56 \ T).card := Finset.card_pos.mpr ⟨31, h31rem⟩
    omega
  have hSa_lower : (1:ℚ)/31 + ((k:ℚ)-1)/277 ≤ (∑ a ∈ AW56 \ T, (1:ℚ)/a) := by
    have hsplit : (∑ a ∈ AW56 \ T, (1:ℚ)/a) = 1/31 + ∑ a ∈ (AW56 \ T).erase 31, (1:ℚ)/a := by
      conv_lhs => rw [← Finset.insert_erase h31rem]
      rw [Finset.sum_insert (by simp)]
      ring
    have hRcard : ((AW56 \ T).erase 31).card = k - 1 := by
      rw [Finset.card_erase_of_mem h31rem, ← hkdef]
    have hRbound : (∑ a ∈ (AW56 \ T).erase 31, (1:ℚ)/a) ≥ (((AW56 \ T).erase 31).card : ℚ)/277 := by
      have hc : (∑ a ∈ (AW56 \ T).erase 31, ((1:ℚ)/277)) ≤ (∑ a ∈ (AW56 \ T).erase 31, (1:ℚ)/a) := by
        apply Finset.sum_le_sum; intro a ha
        have haA : a ∈ AW56 := (Finset.mem_sdiff.mp (Finset.mem_erase.mp ha).2).1
        have hpos : (0:ℚ) < (a:ℚ) := by have := AW56_ge7 a haA; exact_mod_cast (by omega : 0 < a)
        exact one_div_le_one_div_of_le hpos (by exact_mod_cast AW56_le277 a haA)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hc
      exact hc
    rw [hsplit]
    have hRcardq : (((AW56 \ T).erase 31).card : ℚ) = (k:ℚ) - 1 := by
      rw [hRcard]; simpa using Nat.cast_sub hk1
    rw [← hRcardq]
    linarith [hRbound]
  have hcardT_le : (T \ AW56).card ≤ k + 7 := by
    have hd1 : (T \ AW56).card = T.card - (T ∩ AW56).card := by
      rw [Finset.card_sdiff, Finset.inter_comm AW56 T]
    have hd2 : k = 56 - (T ∩ AW56).card := by
      rw [hkdef, Finset.card_sdiff, AW56_card, Finset.inter_comm]
    have hc56 : (T ∩ AW56).card ≤ 56 := by
      rw [← AW56_card]; exact Finset.card_le_card Finset.inter_subset_right
    omega
  have hSb_upper : (∑ b ∈ T \ AW56, (1:ℚ)/b) ≤ ((k:ℚ)+7)/281 := by
    have hc : (∑ b ∈ T \ AW56, (1:ℚ)/b) ≤ (∑ b ∈ T \ AW56, ((1:ℚ)/281)) := by
      apply Finset.sum_le_sum; intro b hb
      have hbT : b ∈ T := (Finset.mem_sdiff.mp hb).1
      have hbnotA : b ∉ AW56 := (Finset.mem_sdiff.mp hb).2
      have hbge : 281 ≤ b := by
        by_contra hlt; push_neg at hlt
        exact hbnotA (prime_mem_AW56_le280 b (hge7 b hbT) (by omega) (hprime b hbT))
      exact one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 281) (by exact_mod_cast hbge)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hc
    have hcast : ((T \ AW56).card : ℚ) ≤ (k:ℚ) + 7 := by exact_mod_cast hcardT_le
    have h1 : ((T \ AW56).card : ℚ) * (1/281) ≤ ((k:ℚ)+7) * (1/281) := by
      apply mul_le_mul_of_nonneg_right hcast (by norm_num)
    linarith [hc, h1]
  have hprod_ge : 7 ^ 6 ≤ P := by
    have h1 : 7 ^ 6 ≤ 7 ^ T.card := Nat.pow_le_pow_right (by norm_num) hcard6
    have h2 : 7 ^ T.card ≤ P := by
      rw [hPdef]
      have h2' : T.prod (fun _ : ℕ => 7) = 7 ^ T.card := by rw [Finset.prod_const]
      rw [← h2']
      apply Finset.prod_le_prod
      intro x hx; exact hge7 x hx
    linarith
  have hcorr : 900/(31*(P:ℚ)) ≤ 900/(31*(7^6:ℚ)) := by
    have hPge : (7^6 : ℚ) ≤ (P:ℚ) := by exact_mod_cast hprod_ge
    have hpos1 : (0:ℚ) < 31*(7^6:ℚ) := by norm_num
    have hle : 31*(7^6:ℚ) ≤ 31*(P:ℚ) := by linarith
    have h1 : (1:ℚ)/(31*(P:ℚ)) ≤ 1/(31*(7^6:ℚ)) := one_div_le_one_div_of_le hpos1 hle
    have h3 : 900 * ((1:ℚ)/(31*(P:ℚ))) ≤ 900 * (1/(31*(7^6:ℚ))) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℚ) ≤ 900)
    calc 900/(31*(P:ℚ)) = 900 * ((1:ℚ)/(31*(P:ℚ))) := by ring
      _ ≤ 900 * (1/(31*(7^6:ℚ))) := h3
      _ = 900/(31*(7^6:ℚ)) := by ring
  have h_lt : (∑ a ∈ AW56 \ T, (1:ℚ)/a) - (∑ b ∈ T \ AW56, (1:ℚ)/b) < 9017/2412947 := by
    rw [heq]
    have hn : (97:ℚ)/100 - 30/31 + 900/(31*(7^6:ℚ)) < 9017/2412947 := by norm_num
    have hA : (∑ p ∈ AW56, (1:ℚ)/p) < 97/100 := AW56_sum_lt97
    linarith [hA, hcorr, hn]
  have h_ge : (9017:ℚ)/2412947 ≤ (∑ a ∈ AW56 \ T, (1:ℚ)/a) - (∑ b ∈ T \ AW56, (1:ℚ)/b) := by
    have h1 : (1:ℚ)/31 + ((k:ℚ)-1)/277 - (((k:ℚ)+7)/281)
        ≤ (∑ a ∈ AW56 \ T, (1:ℚ)/a) - (∑ b ∈ T \ AW56, (1:ℚ)/b) := by
      linarith [hSa_lower, hSb_upper]
    have harith : (9017:ℚ)/2412947 ≤ (1:ℚ)/31 + ((k:ℚ)-1)/277 - (((k:ℚ)+7)/281) := by
      have hkeq : (1:ℚ)/31 + ((k:ℚ)-1)/277 - (((k:ℚ)+7)/281)
          = 9017/2412947 + (k:ℚ)*(4/(277*281)) := by
        field_simp; ring
      rw [hkeq]
      have hk0 : (0:ℚ) ≤ (k:ℚ) := by exact_mod_cast Nat.zero_le k
      have h2 : (0:ℚ) ≤ (k:ℚ)*(4/(277*281)) := by
        apply mul_nonneg hk0; norm_num
      linarith
    linarith [h1, harith]
  linarith [h_ge, h_lt]
-- simp.AI include end: card_le_63_no_235p_sum

theorem cycle_235p_card_le_63_excluded (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hcard6 : 6 ≤ N.primeFactors.card) (hcard : N.primeFactors.card ≤ 63) : False := by
  have hprime : ∀ q ∈ N.primeFactors, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hge7 : ∀ q ∈ N.primeFactors, 7 ≤ q := fun q hq => primeFactors_235p_ge_seven p N q hp hp7 hN hq
  have hNne : (N:ℚ) ≠ 0 := by
    have h0 : 0 < N := by omega
    exact_mod_cast (by omega : N ≠ 0)
  have hstep : ∀ q ∈ N.primeFactors, (1:ℚ)/(q:ℚ) = ((N / q : ℕ) : ℚ)/(N:ℚ) := by
    intro q hq
    have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hqne0 : (q:ℚ) ≠ 0 := by
      have hqpos : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
      exact_mod_cast (by omega : q ≠ 0)
    have hmul : (q:ℚ) * ((N / q : ℕ) : ℚ) = (N:ℚ) := by
      have h := Nat.mul_div_cancel' hqdvd
      exact_mod_cast h
    have hlhs : (1:ℚ)/(q:ℚ) * (N:ℚ) = ((N / q : ℕ) : ℚ) := by
      rw [← hmul]
      field_simp
    exact (eq_div_iff hNne).mpr hlhs
  have hsum0 : (∑ q ∈ N.primeFactors, (1:ℚ)/q) = ((30 * p : ℕ) : ℚ)/((N:ℕ) : ℚ) := by
    calc ∑ q ∈ N.primeFactors, (1:ℚ)/q
        = ∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℚ)/(N:ℚ) := Finset.sum_congr rfl hstep
      _ = (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℚ))/(N:ℚ) := by rw [Finset.sum_div]
      _ = ((30 * p : ℕ) : ℚ)/((N:ℕ) : ℚ) := by
            rw [← Nat.cast_sum, hderiv]
  have hprodN : (N.primeFactors.prod (fun x => x) : ℕ) = N := by
    have h := prod_primeFactors_squarefree N hsq
    simpa using h.symm
  have hsum' : (∑ q ∈ N.primeFactors, (1:ℚ)/q)
      = (30:ℚ)/31 - 900 / (31 * ((N.primeFactors.prod (fun x => x) : ℕ) : ℚ)) := by
    rw [hprodN, hsum0, hN]
    have hpne : (0:ℚ) < (p:ℚ) := by
      have h0 : 0 < p := by omega
      exact_mod_cast h0
    push_cast
    have hd : (31 * (p:ℚ) + 30) ≠ 0 := by positivity
    field_simp
    ring
  exact card_le_63_no_235p_sum N.primeFactors hprime hge7 hcard6 hcard hsum'
-- simp.AI include end: cycle_235p_card_le_63_excluded

-- simp.AI include begin: cycle_235p_card_64_excluded sha256=5658bf8f58175ca06a7a83d864a0bbe6f1ea1697052d64308938e63510b72698
set_option maxHeartbeats 4000000

def L64 : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331]

def rep (l : List ℕ) : ℚ := (l.map (fun p : ℕ => (1:ℚ)/p)).sum

theorem L64_nodup : L64.Nodup := by decide

theorem L64_card : L64.toFinset.card = 64 := by decide

theorem L64_ge1 : ∀ a ∈ L64.toFinset, 1 ≤ a := by decide

theorem L64_le331 : ∀ a ∈ L64.toFinset, a ≤ 331 := by decide

theorem L64_31 : (31:ℕ) ∈ L64.toFinset := by decide

theorem L64_init : ∀ x ∈ Finset.range 332, Nat.Prime x → 7 ≤ x → x ∈ L64.toFinset := by decide

theorem rep64_lt : rep L64 < 996/1000 := by
  simp only [rep, L64, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

theorem rep64_gt : (30:ℚ)/31 < rep L64 := by
  simp only [rep, L64, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

theorem L64_sum_lt : (∑ p ∈ L64.toFinset, (1:ℚ)/p) < 996/1000 := by
  rw [List.sum_toFinset (fun p : ℕ => (1:ℚ)/p) L64_nodup]
  exact rep64_lt

theorem L64_sum_gt : (30:ℚ)/31 < ∑ p ∈ L64.toFinset, (1:ℚ)/p := by
  rw [List.sum_toFinset (fun p : ℕ => (1:ℚ)/p) L64_nodup]
  exact rep64_gt

theorem L64_hnum : (∑ a ∈ L64.toFinset, (1:ℚ)/a) - (30:ℚ)/31 + 900/(31*(7:ℚ)^64)
    < (1:ℚ)/31 - (1:ℚ)/((331:ℕ)+1) := by
  have hc : (996:ℚ)/1000 - 30/31 + 900/(31*(7:ℚ)^64) < 1/31 - 1/((331:ℕ)+1) := by norm_num
  linarith [L64_sum_lt, hc]

-- simp.AI include begin: primeFactors_235p_ge_seven sha256=982f04bf7f8924319035c29d522cdbf5af65c7bf861ca08647a5c0dfb4fce64d
theorem no_235p_sum_window (T W : Finset ℕ) (M : ℕ)
    (hprime : ∀ q ∈ T, Nat.Prime q)
    (hge7 : ∀ q ∈ T, 7 ≤ q)
    (h31T : 31 ∉ T)
    (hTcard : T.card = W.card)
    (h31W : 31 ∈ W)
    (hWpos : ∀ a ∈ W, 1 ≤ a)
    (hWmax : ∀ a ∈ W, a ≤ M)
    (hWinit : ∀ b : ℕ, Nat.Prime b → 7 ≤ b → b ≤ M → b ∈ W)
    (hWsum : (30:ℚ)/31 < ∑ a ∈ W, (1:ℚ)/a)
    (hnum : (∑ a ∈ W, (1:ℚ)/a) - (30:ℚ)/31 + 900/(31*(7:ℚ)^T.card)
        < (1:ℚ)/31 - (1:ℚ)/((M:ℚ)+1))
    (hsum : (∑ q ∈ T, (1:ℚ)/q) = (30:ℚ)/31 - 900 / (31 * ((T.prod (fun x => x) : ℕ) : ℚ))) : False := by
  set P : ℕ := T.prod (fun x => x) with hPdef
  have hPpos : 0 < P := by
    rw [hPdef]
    exact Finset.prod_pos (fun q hq => by have := hge7 q hq; omega)
  have hΔeq : (∑ a ∈ W, (1:ℚ)/a) - (∑ q ∈ T, (1:ℚ)/q)
      = (∑ a ∈ W, (1:ℚ)/a) - (30:ℚ)/31 + 900/(31*(P:ℚ)) := by
    rw [hsum]; ring
  have hΔsplit : (∑ a ∈ W, (1:ℚ)/a) - (∑ q ∈ T, (1:ℚ)/q)
      = (∑ a ∈ W \ T, (1:ℚ)/a) - (∑ b ∈ T \ W, (1:ℚ)/b) := by
    have hIA : (∑ a ∈ W, (1:ℚ)/a) = (∑ a ∈ W ∩ T, (1:ℚ)/a) + (∑ a ∈ W \ T, (1:ℚ)/a) := by
      have hdisj : Disjoint (W ∩ T) (W \ T) := by
        rw [Finset.disjoint_left]; intro x hx hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx).2
      have hU : W = (W ∩ T) ∪ (W \ T) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      conv_lhs => rw [hU]
      rw [Finset.sum_union hdisj]
    have hIB : (∑ q ∈ T, (1:ℚ)/q) = (∑ b ∈ W ∩ T, (1:ℚ)/b) + (∑ b ∈ T \ W, (1:ℚ)/b) := by
      have hdisj : Disjoint (W ∩ T) (T \ W) := by
        rw [Finset.disjoint_left]; intro x hx hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx).1
      have hU : T = (W ∩ T) ∪ (T \ W) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      conv_lhs => rw [hU]
      rw [Finset.sum_union hdisj]
    rw [hIA, hIB]; ring
  have hPge : (7:ℚ)^T.card ≤ (P:ℚ) := by
    have h1 : 7^T.card ≤ P := by
      rw [hPdef]
      have h2 : T.prod (fun _ : ℕ => 7) = 7^T.card := by simp
      rw [← h2]
      apply Finset.prod_le_prod
      intro x hx
      exact hge7 x hx
    exact_mod_cast h1
  have hcorr : 900/(31*(P:ℚ)) ≤ 900/(31*(7:ℚ)^T.card) := by
    have hpos1 : (0:ℚ) < 31*(7:ℚ)^T.card := by positivity
    have hle : 31*(7:ℚ)^T.card ≤ 31*(P:ℚ) := by linarith
    have h1 : (1:ℚ)/(31*(P:ℚ)) ≤ 1/(31*(7:ℚ)^T.card) := one_div_le_one_div_of_le hpos1 hle
    have h3 : (900:ℚ) * ((1:ℚ)/(31*(P:ℚ))) ≤ 900 * (1/(31*(7:ℚ)^T.card)) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℚ) ≤ 900)
    calc 900/(31*(P:ℚ)) = 900 * ((1:ℚ)/(31*(P:ℚ))) := by ring
      _ ≤ 900 * (1/(31*(7:ℚ)^T.card)) := h3
      _ = 900/(31*(7:ℚ)^T.card) := by ring
  have hupper : (∑ a ∈ W, (1:ℚ)/a) - (∑ q ∈ T, (1:ℚ)/q) < (1:ℚ)/31 - (1:ℚ)/((M:ℚ)+1) := by
    rw [hΔeq]
    linarith [hcorr, hnum]
  have hd1 : (T \ W).card = T.card - (T ∩ W).card := by
    rw [Finset.card_sdiff, Finset.inter_comm W T]
  have hd2 : (W \ T).card = W.card - (W ∩ T).card := by
    rw [Finset.card_sdiff, Finset.inter_comm T W]
  have hkeq : (T \ W).card = (W \ T).card := by
    have h3 : (T ∩ W).card = (W ∩ T).card := by rw [Finset.inter_comm]
    omega
  set k : ℕ := (W \ T).card with hkdef
  by_cases hk0 : k = 0
  · have hΔ0 : (∑ a ∈ W, (1:ℚ)/a) - (∑ q ∈ T, (1:ℚ)/q) = 0 := by
      rw [hΔsplit]
      have hWT : W \ T = ∅ := Finset.card_eq_zero.mp (by rw [← hkdef]; exact hk0)
      have hTW : T \ W = ∅ := Finset.card_eq_zero.mp (by rw [hkeq]; exact hk0)
      rw [hWT, hTW]; simp
    have hpos : (0:ℚ) < (∑ a ∈ W, (1:ℚ)/a) - (∑ q ∈ T, (1:ℚ)/q) := by
      rw [hΔeq]
      have h1 : (0:ℚ) < (∑ a ∈ W, (1:ℚ)/a) - (30:ℚ)/31 := by linarith [hWsum]
      have h2 : (0:ℚ) < 900/(31*(P:ℚ)) := by
        apply div_pos (by norm_num)
        positivity
      linarith
    linarith
  · have hk1 : 1 ≤ k := by omega
    have hMpos : (0:ℚ) < (M:ℚ) := by
      have h31 : 31 ≤ M := by have := hWmax 31 h31W; omega
      exact_mod_cast (by omega : 0 < M)
    have h31WT : (31:ℕ) ∈ W \ T := Finset.mem_sdiff.mpr ⟨h31W, h31T⟩
    have hSW : (∑ a ∈ W \ T, (1:ℚ)/a) = (1:ℚ)/31 + ∑ a ∈ (W \ T).erase 31, (1:ℚ)/a := by
      conv_lhs => rw [← Finset.insert_erase h31WT]
      rw [Finset.sum_insert (by simp)]
      ring
    have hRcard : ((W \ T).erase 31).card = k - 1 := by
      rw [Finset.card_erase_of_mem h31WT, ← hkdef]
    have hRbound : (∑ a ∈ (W \ T).erase 31, (1:ℚ)/a) ≥ (((W \ T).erase 31).card : ℚ)/M := by
      have hc : (∑ a ∈ (W \ T).erase 31, ((1:ℚ)/M)) ≤ (∑ a ∈ (W \ T).erase 31, (1:ℚ)/a) := by
        apply Finset.sum_le_sum
        intro a ha
        have haW : a ∈ W := (Finset.mem_sdiff.mp (Finset.mem_erase.mp ha).2).1
        have hpos : (0:ℚ) < (a:ℚ) := by
          have := hWpos a haW
          exact_mod_cast (by omega : 0 < a)
        exact one_div_le_one_div_of_le hpos (by exact_mod_cast hWmax a haW)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hc
      exact hc
    have hRcardq : (((W \ T).erase 31).card : ℚ) = (k:ℚ) - 1 := by
      rw [hRcard]; simpa using Nat.cast_sub hk1
    have hSAlower : (1:ℚ)/31 + ((k:ℚ)-1)/M ≤ (∑ a ∈ W \ T, (1:ℚ)/a) := by
      rw [hSW, ← hRcardq]
      linarith [hRbound]
    have hSb_upper : (∑ b ∈ T \ W, (1:ℚ)/b) ≤ (k:ℚ) * ((1:ℚ)/((M:ℚ)+1)) := by
      have hc : (∑ b ∈ T \ W, (1:ℚ)/b) ≤ (∑ b ∈ T \ W, ((1:ℚ)/((M:ℚ)+1))) := by
        apply Finset.sum_le_sum
        intro b hb
        have hbT : b ∈ T := (Finset.mem_sdiff.mp hb).1
        have hbnotW : b ∉ W := (Finset.mem_sdiff.mp hb).2
        have hbge : M + 1 ≤ b := by
          by_contra hlt
          push_neg at hlt
          exact hbnotW (hWinit b (hprime b hbT) (hge7 b hbT) (by omega))
        exact one_div_le_one_div_of_le (by positivity : (0:ℚ) < ((M:ℚ)+1)) (by exact_mod_cast hbge)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hc
      have hkeqq : ((T \ W).card : ℚ) = (k:ℚ) := by rw [hkeq]
      rw [hkeqq] at hc
      calc (∑ b ∈ T \ W, (1:ℚ)/b) ≤ (k:ℚ) / ((M:ℚ)+1) := hc
        _ = (k:ℚ) * ((1:ℚ)/((M:ℚ)+1)) := by ring
    have harith : (1:ℚ)/31 - (1:ℚ)/((M:ℚ)+1)
        ≤ (1:ℚ)/31 + ((k:ℚ)-1)/M - (k:ℚ) * ((1:ℚ)/((M:ℚ)+1)) := by
      have hMle : (1:ℚ)/((M:ℚ)+1) ≤ (1:ℚ)/M := by
        apply one_div_le_one_div_of_le hMpos (by linarith)
      have hnn : (0:ℚ) ≤ (k:ℚ) - 1 := by
        have hkg : (1:ℚ) ≤ (k:ℚ) := by exact_mod_cast hk1
        linarith
      have hstep := mul_le_mul_of_nonneg_left hMle hnn
      have hk : (k:ℚ) * ((1:ℚ)/((M:ℚ)+1))
          = ((k:ℚ)-1) * ((1:ℚ)/((M:ℚ)+1)) + (1:ℚ)/((M:ℚ)+1) := by ring
      rw [hk]
      have hdiv : (((k:ℚ)-1) * ((1:ℚ)/((M:ℚ)+1))) = ((k:ℚ)-1)/((M:ℚ)+1) := by ring
      have hdiv2 : (((k:ℚ)-1) * ((1:ℚ)/M)) = ((k:ℚ)-1)/M := by ring
      rw [hdiv, hdiv2] at hstep
      linarith [hstep]
    have hlower : (1:ℚ)/31 - (1:ℚ)/((M:ℚ)+1)
        ≤ (∑ a ∈ W \ T, (1:ℚ)/a) - (∑ b ∈ T \ W, (1:ℚ)/b) := by
      linarith [hSAlower, hSb_upper, harith]
    rw [hΔsplit] at hupper
    linarith [hlower, hupper]
-- simp.AI include end: no_235p_sum_window
theorem cycle_235p_card_64_excluded (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p)
    (hcard : N.primeFactors.card = 64) : False := by
  have hprime : ∀ q ∈ N.primeFactors, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hge7 : ∀ q ∈ N.primeFactors, 7 ≤ q := fun q hq => primeFactors_235p_ge_seven p N q hp hp7 hN hq
  have h31notin : (31:ℕ) ∉ N.primeFactors := by
    intro hm
    have hdvd : (31:ℕ) ∣ N := Nat.dvd_of_mem_primeFactors hm
    rw [hN] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hk2 : 31 * (k - p) = 30 := by omega
    have h30 : (31:ℕ) ∣ 30 := ⟨k - p, hk2.symm⟩
    omega
  have hNne : (N:ℚ) ≠ 0 := by
    have h0 : 0 < N := by omega
    exact_mod_cast (by omega : N ≠ 0)
  have hstep : ∀ q ∈ N.primeFactors, (1:ℚ)/(q:ℚ) = ((N / q : ℕ) : ℚ)/(N:ℚ) := by
    intro q hq
    have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hqpos : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
    have hqne0 : (q:ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hmul : (q:ℚ) * ((N / q : ℕ) : ℚ) = (N:ℚ) := by
      have h := Nat.mul_div_cancel' hqdvd
      exact_mod_cast h
    have hlhs : (1:ℚ)/(q:ℚ) * (N:ℚ) = ((N / q : ℕ) : ℚ) := by
      rw [← hmul]
      field_simp
    exact (eq_div_iff hNne).mpr hlhs
  have hsum0 : (∑ q ∈ N.primeFactors, (1:ℚ)/q) = ((30 * p : ℕ) : ℚ)/((N:ℕ) : ℚ) := by
    calc ∑ q ∈ N.primeFactors, (1:ℚ)/q
        = ∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℚ)/(N:ℚ) := Finset.sum_congr rfl hstep
      _ = (∑ q ∈ N.primeFactors, ((N / q : ℕ) : ℚ))/(N:ℚ) := by rw [Finset.sum_div]
      _ = ((30 * p : ℕ) : ℚ)/((N:ℕ) : ℚ) := by
            rw [← Nat.cast_sum, hderiv]
  have hprodN : (N.primeFactors.prod (fun x => x) : ℕ) = N := by
    have h := prod_primeFactors_squarefree N hsq
    simpa using h.symm
  have hsum' : (∑ q ∈ N.primeFactors, (1:ℚ)/q)
      = (30:ℚ)/31 - 900 / (31 * ((N.primeFactors.prod (fun x => x) : ℕ) : ℚ)) := by
    rw [hprodN, hsum0, hN]
    have hpne : (0:ℚ) < (p:ℚ) := by
      have h0 : 0 < p := by omega
      exact_mod_cast h0
    push_cast
    have hd : 31 * (p:ℚ) + 30 ≠ 0 := by positivity
    field_simp
    ring
  have hTc : N.primeFactors.card = L64.toFinset.card := by rw [hcard, L64_card]
  have hn : (∑ a ∈ L64.toFinset, (1:ℚ)/a) - (30:ℚ)/31
      + 900/(31*(7:ℚ)^N.primeFactors.card)
      < (1:ℚ)/31 - (1:ℚ)/((331:ℕ)+1) := by
    rw [hcard]; exact L64_hnum
  exact no_235p_sum_window N.primeFactors L64.toFinset 331 hprime hge7 h31notin hTc L64_31
    L64_ge1 L64_le331
    (fun b hp' h7 hle => L64_init b (Finset.mem_range.mpr (by omega)) hp' h7)
    L64_sum_gt hn hsum'
-- simp.AI include end: cycle_235p_card_64_excluded

theorem cycle_235p_card_ge_sixty_six (p N : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hderiv : (∑ q ∈ N.primeFactors, N / q) = 30 * p) : 66 ≤ N.primeFactors.card := by
  have hge := cycle_235p_card_ge_fiftyeight p N hp hp7 hsq hN hderiv
  have hev := cycle_235p_card_even p N hp hp7 hN hderiv
  by_contra hlt
  have hlt' : N.primeFactors.card < 66 := by omega
  obtain ⟨k, hk⟩ := hev
  rw [hk] at hge hlt'
  have hklo : 29 ≤ k := by omega
  have hkhi : k ≤ 32 := by omega
  interval_cases k
  · have hc : N.primeFactors.card ≤ 63 := by omega
    exact cycle_235p_card_le_63_excluded p N hp hp7 hsq hN hderiv (by omega) hc
  · have hc : N.primeFactors.card ≤ 63 := by omega
    exact cycle_235p_card_le_63_excluded p N hp hp7 hsq hN hderiv (by omega) hc
  · have hc : N.primeFactors.card ≤ 63 := by omega
    exact cycle_235p_card_le_63_excluded p N hp hp7 hsq hN hderiv (by omega) hc
  · have hc : N.primeFactors.card = 64 := by omega
    exact cycle_235p_card_64_excluded p N hp hp7 hsq hN hderiv hc
-- simp.AI include end: cycle_235p_card_ge_sixty_six

-- simp.AI include begin: prod66_mod30_le_235p_of_card sha256=572a23efedb8215aec3afc934cc579eb1118a948409e80349d84c99b22aa5f4f
theorem prod66_mod30_ge (T : Finset ℕ)
    (hcop : ∀ q ∈ T, 7 ≤ q ∧ Nat.Coprime q 30) (hcard : T.card = 66) :
    10 ^ 127 ≤ ∏ q ∈ T, q := by
  classical
  let val : ℕ → ℕ := fun i =>
    30 * (i / 8) + match i % 8 with
      | 0 => 7 | 1 => 11 | 2 => 13 | 3 => 17 | 4 => 19 | 5 => 23 | 6 => 29 | _ => 31
  have hcount : ∀ i : ℕ, i < 66 →
      Nat.count (fun n => 7 ≤ n ∧ Nat.Coprime n 30) (val i) = i := by
    intro i hi
    interval_cases i <;> decide
  let e := T.orderEmbOfFin hcard
  have hmem : ∀ i : Fin 66, e i ∈ T := fun i => Finset.orderEmbOfFin_mem T hcard i
  have hval_le : ∀ i : Fin 66, val i.1 ≤ e i := by
    intro i
    by_contra hnl
    have hlt : e i < val i.1 := Nat.lt_of_not_le hnl
    have hS : ((Finset.univ : Finset (Fin (i.1 + 1))).image
        (fun k => e ⟨k.1, by have := k.2; omega⟩)).card = i.1 + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        apply Fin.ext
        have h := e.injective hab
        simpa using congrArg Fin.val h
    have hsub : ((Finset.univ : Finset (Fin (i.1 + 1))).image
        (fun k => e ⟨k.1, by have := k.2; omega⟩)) ⊆
        Finset.filter (fun n => 7 ≤ n ∧ Nat.Coprime n 30) (Finset.range (val i.1)) := by
      intro y hy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
      have hk : k.1 ≤ i.1 := by have := k.2; omega
      have h1 : e ⟨k.1, by have := k.2; omega⟩ ≤ e i := e.monotone hk
      have h2 : e ⟨k.1, by have := k.2; omega⟩ < val i.1 := lt_of_le_of_lt h1 hlt
      have hyT : e ⟨k.1, by have := k.2; omega⟩ ∈ T := hmem _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, ?_⟩
      exact hcop _ hyT
    have hle := Finset.card_le_card hsub
    rw [hS] at hle
    rw [← Nat.count_eq_card_filter_range] at hle
    have hc := hcount i.1 (by omega)
    omega
  have hprod_le : ∏ i : Fin 66, val i.1 ≤ ∏ i : Fin 66, e i :=
    Finset.prod_le_prod (s := (Finset.univ : Finset (Fin 66)))
      (f := fun i : Fin 66 => val i.1) (g := fun i : Fin 66 => e i)
      (fun i _ => hval_le i)
  have hprodval : (10 ^ 127 : ℕ) ≤ ∏ i : Fin 66, val i.1 := by decide
  have himg : Finset.image e Finset.univ = T := Finset.image_orderEmbOfFin_univ T hcard
  have hprode : ∏ i : Fin 66, e i = ∏ q ∈ T, q := by
    rw [← himg, Finset.prod_image]
    intro a _ b _ hab
    exact e.injective hab
  rw [← hprode]
  exact le_trans hprodval hprod_le

theorem prod66_mod30_le_235p_of_card (N : ℕ) (hsq : Squarefree N)
    (hcard : 66 ≤ N.primeFactors.card) (h7 : ∀ q ∈ N.primeFactors, 7 ≤ q) :
    10 ^ 127 ≤ N := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hcop : ∀ q ∈ T, 7 ≤ q ∧ Nat.Coprime q 30 := by
    intro q hq
    have hq' := hTsub hq
    have hprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq'
    have h7q : 7 ≤ q := h7 q hq'
    refine ⟨h7q, ?_⟩
    have h2 : Nat.Coprime q 2 := (hprime.coprime_iff_not_dvd).mpr (by
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega)
    have h3 : Nat.Coprime q 3 := (hprime.coprime_iff_not_dvd).mpr (by
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega)
    have h5 : Nat.Coprime q 5 := (hprime.coprime_iff_not_dvd).mpr (by
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega)
    have h6 : Nat.Coprime q 6 := by
      have h := Nat.Coprime.mul_right h2 h3
      simpa using h
    have h30 : Nat.Coprime q 30 := by
      have h := Nat.Coprime.mul_right h6 h5
      simpa using h
    exact h30
  have h1 := prod66_mod30_ge T hcop hTcard
  have hone : T ∪ (N.primeFactors \ T) = N.primeFactors := Finset.union_sdiff_of_subset hTsub
  have hdisj : Disjoint T (N.primeFactors \ T) := Finset.disjoint_sdiff
  have hpos : 1 ≤ ∏ q ∈ N.primeFactors \ T, q :=
    Finset.one_le_prod (fun q hq =>
      (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hq).1).1.one_lt.le)
  have hle : ∏ q ∈ T, q ≤ ∏ q ∈ N.primeFactors, q := by
    conv_rhs => rw [← hone]
    rw [Finset.prod_union hdisj]
    exact Nat.le_mul_of_pos_right (∏ q ∈ T, q) (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hle
  exact le_trans h1 hle
-- simp.AI include end: prod66_mod30_le_235p_of_card

theorem cycle_235p_prime_sq_le_1024p (p N q : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hsq : Squarefree N) (hN : N = 31 * p + 30)
    (hNM : (∑ q' ∈ N.primeFactors, N / q') = 30 * p)
    (hq : q ∈ N.primeFactors) : q ^ 2 ≤ 1024 * p := by
  have hcard : 66 ≤ N.primeFactors.card :=
    cycle_235p_card_ge_sixty_six p N hp hp7 hsq hN hNM
  have hsharp : q ^ 2 ≤ 32 * N :=
    cycle_235p_prime_sq_le_sharp p N q hp hp7 hsq hN hNM hcard hq
  have h7 : ∀ r ∈ N.primeFactors, 7 ≤ r :=
    fun r hr => primeFactors_235p_ge_seven p N r hp hp7 hN hr
  have hNbig : 10 ^ 127 ≤ N :=
    prod66_mod30_le_235p_of_card N hsq hcard h7
  have h960 : (31 * 30 + 30 : ℕ) ≤ 10 ^ 127 := by norm_num
  have hp30 : 30 ≤ p := by
    have hle : 31 * 30 + 30 ≤ 31 * p + 30 := by
      have := hN ▸ hNbig
      exact le_trans h960 this
    omega
  omega
