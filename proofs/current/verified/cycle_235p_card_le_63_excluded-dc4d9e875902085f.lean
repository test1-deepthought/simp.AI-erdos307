import Mathlib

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

theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

-- simp.AI include begin: card_le_63_no_235p_sum sha256=acf8ccbe022bf5f5b67f077dbe42c3972da2a870901d791af0aaf4ecc54e8f0a
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
open Finset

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
