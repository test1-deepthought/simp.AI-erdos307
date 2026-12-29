set_option maxRecDepth 100000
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

-- simp.AI include begin: no_235p_sum_window sha256=df38e5eb7b02f6b6fa6f136b229631704b437b3db3abb762f7e89f8de0fe358b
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
