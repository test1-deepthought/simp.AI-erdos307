import Mathlib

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
