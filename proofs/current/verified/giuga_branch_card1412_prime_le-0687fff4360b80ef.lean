import Mathlib

-- simp.AI include begin: giuga_branch_card1412_q_upper sha256=96587bcf0043ffd1143b74ca46eb7f39393cc9808517f5843a30cd7cb143d0e8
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

-- simp.AI include begin: sum_inv_odd_prime_range_1411_lt sha256=ad15c52117ae64badcfb4a732eef8d401af048459c680fccee5d60531f54ee83
set_option maxRecDepth 400000
set_option maxHeartbeats 30000000

def spList2 : List ℕ := (List.range 107).map (fun i => i + 2)

def smallOK2 (n : ℕ) : Bool :=
  decide (2 ≤ n) && spList2.all (fun p => decide (n % p ≠ 0 ∨ n = p))

def rfast2 (n : ℕ) : Prop :=
  (n ≤ 11789 ∧ smallOK2 n = true ∧ n ≠ 2) ∨ (11789 < n ∧ Nat.Prime n ∧ n ≠ 2)

instance rfast2Decidable (n : ℕ) : Decidable (rfast2 n) := by
  unfold rfast2
  infer_instance

theorem spList2_bounds {p : ℕ} (hp : p ∈ spList2) : 2 ≤ p ∧ p ≤ 108 := by
  unfold spList2 at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  omega

theorem spList2_mem {p : ℕ} (h2 : 2 ≤ p) (h108 : p ≤ 108) : p ∈ spList2 := by
  unfold spList2
  rw [List.mem_map]
  exact ⟨p - 2, List.mem_range.mpr (by omega), by omega⟩

theorem smallOK2_of_prime {n : ℕ} (hn : Nat.Prime n) : smallOK2 n = true := by
  unfold smallOK2
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  refine ⟨hn.two_le, ?_⟩
  intro p hp
  rw [decide_eq_true_iff]
  obtain ⟨hp2, hp108⟩ := spList2_bounds hp
  by_cases hpn : n = p
  · exact Or.inr hpn
  · left
    intro hmod
    have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have h1 : p = 1 ∨ p = n := (Nat.dvd_prime hn).mp hdvd
    rcases h1 with h | h
    · omega
    · exact hpn h.symm

theorem prime_of_smallOK2 {n : ℕ} (hn : n ≤ 11789) (h : smallOK2 n = true) : Nat.Prime n := by
  rw [Nat.prime_def_lt]
  unfold smallOK2 at h
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  refine ⟨h2, ?_⟩
  have key : ∀ q : ℕ, 2 ≤ q → q ≤ 108 → q ∣ n → q ≠ n → False := by
    intro q hq2 hq108 hqdvd hqne
    have hmem : q ∈ spList2 := spList2_mem hq2 hq108
    have hcond := hall q hmem
    rw [decide_eq_true_iff] at hcond
    rcases hcond with hmod | heq
    · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hqdvd)
    · exact hqne heq.symm
  intro m hmlt hmdvd
  by_contra hm1
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hmdvd
    have hzero : n = 0 := Nat.eq_zero_of_zero_dvd hmdvd
    omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 from hm1)
  have hpdm : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
  have pdvd : p ∣ n := dvd_trans hpdvd hmdvd
  have plt : p < n := lt_of_le_of_lt hpdm hmlt
  have hp2 : 2 ≤ p := hpprime.two_le
  by_cases hp108 : p ≤ 108
  · exact key p hp2 hp108 pdvd (by omega)
  · have hp109 : 109 ≤ p := by omega
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' pdvd
    have hdiv2 : 2 ≤ n / p := by
      have hpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) pdvd) hpprime.pos
      by_contra hlt
      have h1 : n / p = 1 := by omega
      rw [h1, mul_one] at hmul
      omega
    have hdiv108 : n / p ≤ 108 := by
      have hle : 109 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right (n / p) hp109
      rw [hmul] at hle
      omega
    obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd (show n / p ≠ 1 by omega)
    have hq2 : 2 ≤ q := hqprime.two_le
    have hqle : q ≤ n / p := Nat.le_of_dvd (by omega) hqdvd
    have hq108 : q ≤ 108 := le_trans hqle hdiv108
    have hqdn : q ∣ n := by
      obtain ⟨k, hk⟩ := hqdvd
      exact ⟨p * k, by rw [← hmul, hk]; ring⟩
    have hqne : q ≠ n := by
      have hlt : n / p < n := Nat.div_lt_self (by omega) hpprime.one_lt
      omega
    exact key q hq2 hq108 hqdn hqne

theorem rfast2_iff (n : ℕ) : rfast2 n ↔ Nat.Prime n ∧ n ≠ 2 := by
  unfold rfast2
  by_cases hn : n ≤ 11789
  · constructor
    · rintro (⟨_, h, hne⟩ | ⟨hgt, _, _⟩)
      · exact ⟨prime_of_smallOK2 hn h, hne⟩
      · omega
    · rintro ⟨hp, hne⟩
      exact Or.inl ⟨hn, smallOK2_of_prime hp, hne⟩
  · constructor
    · rintro (⟨hle, _, _⟩ | ⟨_, hp, hne⟩)
      · omega
      · exact ⟨hp, hne⟩
    · rintro ⟨hp, hne⟩
      exact Or.inr ⟨by omega, hp, hne⟩

theorem goal_pred_inf2 : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  rw [hset]
  exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)

theorem rfast2_inf : (Set.ofPred rfast2).Infinite := by
  have hset : Set.ofPred rfast2 = Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) := by
    ext n
    simp only [Set.mem_ofPred_eq]
    exact rfast2_iff n
  rw [hset]
  exact goal_pred_inf2

theorem count_eq_fast2 (a : ℕ) :
    Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) a = Nat.count rfast2 a := by
  induction a with
  | zero => rfl
  | succ n ih =>
      rw [Nat.count_succ, Nat.count_succ, ih]
      by_cases h : rfast2 n
      · rw [if_pos h, if_pos ((rfast2_iff n).mp h)]
      · rw [if_neg h, if_neg (fun hh => h ((rfast2_iff n).mpr hh))]

theorem nth_eq_fast2 (k : ℕ) :
    Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) k = Nat.nth rfast2 k := by
  apply le_antisymm
  · have h1 : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)
        (Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) k) ≤ k :=
      (Nat.count_le_iff_le_nth goal_pred_inf2).mpr le_rfl
    rw [count_eq_fast2] at h1
    exact (Nat.count_le_iff_le_nth rfast2_inf).mp h1
  · have h1 : Nat.count rfast2 (Nat.nth rfast2 k) ≤ k :=
      (Nat.count_le_iff_le_nth rfast2_inf).mpr le_rfl
    rw [← count_eq_fast2] at h1
    exact (Nat.count_le_iff_le_nth goal_pred_inf2).mp h1

theorem sum_nth_eq_sum_filter (r : ℕ → Prop) [DecidablePred r] (f : ℕ → ℚ) (N : ℕ) :
    (∑ i ∈ Finset.range (Nat.count r N), f (Nat.nth r i))
      = ∑ x ∈ Finset.range N, (if r x then f x else 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Nat.count_succ]
      by_cases h : r N
      · rw [if_pos h, Finset.sum_range_succ, Nat.nth_count h, ih]
        rw [Finset.sum_range_succ, if_pos h]
      · rw [if_neg h, add_zero, ih]
        rw [Finset.sum_range_succ, if_neg h, add_zero]

def Tnat2 : ℕ :=
  ∑ x ∈ Finset.range 11789, if rfast2 x then (10^16 / x) else 0

theorem Tnat2_cert : (Tnat2 + 1411) * 981075 < 10^16 * 1962146 := by
  unfold Tnat2
  decide

theorem sum_inv_odd_prime_range_1411_lt :
    ∑ i ∈ Finset.range 1411,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 2 - 4 / 981075 := by
  have hconv : ∀ i : ℕ,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
        = ((Nat.nth rfast2 i : ℕ) : ℚ)⁻¹ := by
    intro i
    rw [nth_eq_fast2 i]
  have hsum : ∑ i ∈ Finset.range 1411,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      = ∑ i ∈ Finset.range 1411, ((Nat.nth rfast2 i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_congr rfl (fun i _ => hconv i)
  rw [hsum]
  have hc : Nat.count rfast2 11789 = 1411 := by decide
  rw [← hc]
  rw [sum_nth_eq_sum_filter rfast2 (fun x : ℕ => ((x : ℕ) : ℚ)⁻¹) 11789]
  have hterm : ∀ x ∈ Finset.range 11789,
      (if rfast2 x then ((x : ℕ) : ℚ)⁻¹ else 0)
        ≤ (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ) := by
    intro x hx
    by_cases h : rfast2 x
    · rw [if_pos h, if_pos h]
      obtain ⟨hpx, hxne⟩ := (rfast2_iff x).mp h
      have hxpos : 0 < x := hpx.pos
      have hnat : 10^16 ≤ x * (10^16 / x + 1) := by
        have hdm := Nat.div_add_mod (10^16) x
        have hmod := Nat.mod_lt (10^16) hxpos
        nlinarith
      have hDq : (0 : ℚ) < (10^16 : ℚ) := by norm_num
      have hnatq : (10^16 : ℚ) ≤ (x : ℚ) * (((10^16 / x : ℕ) : ℚ) + 1) := by
        exact_mod_cast hnat
      have hxinv : 0 ≤ ((x : ℕ) : ℚ)⁻¹ := by positivity
      rw [le_div_iff₀ hDq]
      calc ((x : ℕ) : ℚ)⁻¹ * (10^16 : ℚ)
          ≤ ((x : ℕ) : ℚ)⁻¹ * ((x : ℚ) * (((10^16 / x : ℕ) : ℚ) + 1)) := by
            apply mul_le_mul_of_nonneg_left hnatq hxinv
        _ = ((10^16 / x : ℕ) : ℚ) + 1 := by
            field_simp
    · rw [if_neg h]
      positivity
  have h1 : ∑ x ∈ Finset.range 11789, (if rfast2 x then ((x : ℕ) : ℚ)⁻¹ else 0)
      ≤ ∑ x ∈ Finset.range 11789,
          (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ) :=
    Finset.sum_le_sum hterm
  have h2 : ∑ x ∈ Finset.range 11789,
        (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ)
      = (∑ x ∈ Finset.range 11789,
          (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)) / (10^16 : ℚ) := by
    rw [Finset.sum_div]
  have h3 : ∑ x ∈ Finset.range 11789,
      (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)
      = (Tnat2 : ℚ) + 1411 := by
    have hsplit : ∑ x ∈ Finset.range 11789,
        (if rfast2 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)
        = (∑ x ∈ Finset.range 11789, (if rfast2 x then ((10^16 / x : ℕ) : ℚ) else 0))
          + ∑ x ∈ Finset.range 11789, (if rfast2 x then (1 : ℚ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : rfast2 x <;> simp [h]
    rw [hsplit]
    have hA : ∑ x ∈ Finset.range 11789, (if rfast2 x then ((10^16 / x : ℕ) : ℚ) else 0)
        = (Tnat2 : ℚ) := by
      rw [Tnat2, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : rfast2 x <;> simp [h]
    have hB : ∑ x ∈ Finset.range 11789, (if rfast2 x then (1 : ℚ) else 0) = 1411 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.filter rfast2 (Finset.range 11789)).card = 1411 := by
        rw [← Nat.count_eq_card_filter_range (p := rfast2) (n := 11789), hc]
      exact_mod_cast hcard
    rw [hA, hB]
  rw [h2, h3] at h1
  have hcertQ : (((Tnat2 : ℚ) + 1411) * 981075) < ((10^16 : ℚ) * 1962146) := by
    exact_mod_cast Tnat2_cert
  have hfinal : ((Tnat2 : ℚ) + 1411) / (10^16 : ℚ) < 2 - 4 / 981075 := by
    have hD : (0 : ℚ) < (10^16 : ℚ) := by norm_num
    have hEq : (2 : ℚ) - 4 / 981075 = 1962146 / 981075 := by norm_num
    rw [hEq, lt_div_iff₀ (by norm_num : (0 : ℚ) < 981075)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    nlinarith [hcertQ]
  exact lt_of_le_of_lt h1 hfinal
-- simp.AI include end: sum_inv_odd_prime_range_1411_lt

-- simp.AI include begin: giuga_cofactor_recip_identity sha256=c252bab5c9d51c3067393153f67c2f4fb06cba1d94eb95e640b4c421dc12b0a9
theorem deriv_split_prime_factor (A p : ℕ) (hA : 2 ≤ A) (hsq : Squarefree A)
    (hp : p ∈ A.primeFactors) :
    (∑ q ∈ A.primeFactors, A / q)
      = A / p + p * (∑ t ∈ (A / p).primeFactors, (A / p) / t) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ A := (Nat.mem_primeFactors.mp hp).2.1
  have hAeq : A = p * (A / p) := (Nat.mul_div_cancel' hp_dvd).symm
  have hcop : Nat.Coprime p (A / p) := by
    rw [hp_prime.coprime_iff_not_dvd]
    intro hd
    have h2 : p * p ∣ A := by
      rw [hAeq]
      exact Nat.mul_dvd_mul_left p hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p) hp_prime h2
  have hq0 : A / p ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hAeq
    omega
  have hpf : A.primeFactors = {p} ∪ (A / p).primeFactors := by
    conv_lhs => rw [hAeq]
    rw [Nat.primeFactors_mul hp_prime.ne_zero hq0]
    rw [hp_prime.primeFactors]
  have hdisj : Disjoint ({p} : Finset ℕ) (A / p).primeFactors := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact (hp_prime.coprime_iff_not_dvd.mp hcop) (Nat.mem_primeFactors.mp hmem).2.1
  have hterm : ∀ q ∈ (A / p).primeFactors, A / q = p * ((A / p) / q) := by
    intro q hq
    have hle : q ∣ A / p := (Nat.mem_primeFactors.mp hq).2.1
    conv_lhs => rw [hAeq]
    exact Nat.mul_div_assoc p hle
  rw [hpf, Finset.sum_union hdisj, Finset.sum_congr rfl hterm, Finset.mul_sum]
  rw [Finset.sum_singleton]

theorem giuga_largest_prime_exact_quotient (M q : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hq : q ∈ M.primeFactors) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    q * (2 * (M / q) - (∑ p ∈ (M / q).primeFactors, (M / q) / p)) = M / q + 4 := by
  have hdvd : q ∣ M := (Nat.mem_primeFactors.mp hq).2.1
  have haq : (M / q) * q = M := Nat.div_mul_cancel hdvd
  have hsplit := deriv_split_prime_factor M q hM hsq hq
  rw [h] at hsplit
  set S := ∑ p ∈ (M / q).primeFactors, (M / q) / p with hS
  have hsplit' : 2 * M - 4 = M / q + q * S := by rw [hS]; exact hsplit
  rw [Nat.mul_sub_left_distrib]
  have h2 : q * (2 * (M / q)) = 2 * M := by
    rw [show q * (2 * (M / q)) = 2 * ((M / q) * q) by ring, haq]
  rw [h2]
  have h2M : 2 * M = (M / q + 4) + q * S := by
    have h4 : 2 * M = (2 * M - 4) + 4 := by omega
    rw [h4, hsplit']
    ring
  have hle : q * S ≤ 2 * M := by rw [h2M]; exact Nat.le_add_left _ _
  rw [Nat.sub_eq_iff_eq_add hle]
  exact h2M

theorem giuga_cofactor_recip_identity (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hr : r ∈ M.primeFactors) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    (∑ t ∈ (M / r).primeFactors, (t : ℚ)⁻¹) = 2 - (r : ℚ)⁻¹ - 4 / (M : ℚ) := by
  have hr_dvd : r ∣ M := (Nat.mem_primeFactors.mp hr).2.1
  have hr_prime : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  set X := M / r with hXdef
  set S := ∑ p ∈ X.primeFactors, X / p with hSdef
  have hMr : r * X = M := by rw [hXdef]; exact Nat.mul_div_cancel' hr_dvd
  have hX0 : X ≠ 0 := by
    intro hz; rw [hz, Nat.mul_zero] at hMr; omega
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr_prime.ne_zero
  have hXq : (X : ℚ) ≠ 0 := by exact_mod_cast hX0
  have hq := giuga_largest_prime_exact_quotient M r hM hsq hr h
  have hqXS : r * (2 * X - S) = X + 4 := by
    have h1 : M / r = X := hXdef.symm
    have h2 : (∑ p ∈ (M / r).primeFactors, (M / r) / p) = S := by
      rw [← hXdef, ← hSdef]
    rw [h2, h1] at hq
    exact hq
  have hsub : S ≤ 2 * X := by
    by_contra hc; push_neg at hc
    have hz : 2 * X - S = 0 := by omega
    rw [hz, Nat.mul_zero] at hqXS
    omega
  have hterm : ∀ t ∈ X.primeFactors,
      (t : ℚ)⁻¹ = ((X / t : ℕ) : ℚ) * (X : ℚ)⁻¹ := by
    intro t ht
    have ht_prime : Nat.Prime t := (Nat.mem_primeFactors.mp ht).1
    have ht_dvd : t ∣ X := (Nat.mem_primeFactors.mp ht).2.1
    have hXt : t * (X / t) = X := Nat.mul_div_cancel' ht_dvd
    have h1 : (X : ℚ) = (t : ℚ) * ((X / t : ℕ) : ℚ) := by
      conv_lhs => rw [← hXt]
      push_cast; ring
    have h2 : ((X / t : ℕ) : ℚ) ≠ 0 := by
      intro hz
      have : (X : ℚ) = 0 := by rw [h1, hz, mul_zero]
      exact hXq this
    rw [h1, mul_inv, mul_comm ((t : ℚ)⁻¹) (((X / t : ℕ) : ℚ)⁻¹), ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hsum : (∑ t ∈ X.primeFactors, (t : ℚ)⁻¹) = (S : ℚ) * (X : ℚ)⁻¹ := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    rw [hSdef]
    push_cast
    rfl
  have hqQ : (r : ℚ) * (2 * (X : ℚ) - (S : ℚ)) = (X : ℚ) + 4 := by
    have hc := congrArg (fun z : ℕ => (z : ℚ)) hqXS
    rw [Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_add] at hc
    push_cast at hc
    simpa using hc
  have h2 : 2 * (X : ℚ) - (S : ℚ) = ((X : ℚ) + 4) / (r : ℚ) := by
    field_simp
    linear_combination hqQ
  have hSeq : (S : ℚ) = 2 * (X : ℚ) - ((X : ℚ) + 4) / (r : ℚ) := by
    linarith [h2]
  rw [hsum, hSeq, ← hMr]
  push_cast
  field_simp
  ring
-- simp.AI include end: giuga_cofactor_recip_identity

theorem giuga_branch_card1412_q_upper (M r : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) (hcard : M.primeFactors.card = 1412)
    (hr : r ∈ M.primeFactors) :
    (4 : ℚ) / 981075 < (r : ℚ)⁻¹ + 4 / (M : ℚ) := by
  have hr_prime : Nat.Prime r := (Nat.mem_primeFactors.mp hr).1
  have hr_dvd : r ∣ M := (Nat.mem_primeFactors.mp hr).2.1
  set X := M / r with hXdef
  have hMr : r * X = M := by
    rw [hXdef]
    exact Nat.mul_div_cancel' hr_dvd
  have hX0 : X ≠ 0 := by
    intro hz
    rw [hz, Nat.mul_zero] at hMr
    omega
  have hcop : Nat.Coprime r X := by
    rw [hr_prime.coprime_iff_not_dvd]
    intro hd
    have h2 : r * r ∣ M := by
      rw [← hMr]
      exact Nat.mul_dvd_mul_left r hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq r) hr_prime h2
  have hpf : M.primeFactors = {r} ∪ X.primeFactors := by
    conv_lhs => rw [← hMr]
    rw [Nat.primeFactors_mul hr_prime.ne_zero hX0]
    rw [hr_prime.primeFactors]
  have hdisj : Disjoint ({r} : Finset ℕ) X.primeFactors := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact (hr_prime.coprime_iff_not_dvd.mp hcop) (Nat.mem_primeFactors.mp hmem).2.1
  have hcardX : X.primeFactors.card = 1411 := by
    have hc := congrArg Finset.card hpf
    rw [hcard, Finset.card_union_of_disjoint hdisj, Finset.card_singleton] at hc
    omega
  have hodd_prime : ∀ t ∈ X.primeFactors, Nat.Prime t ∧ t ≠ 2 := by
    intro t ht
    have ht_prime : Nat.Prime t := (Nat.mem_primeFactors.mp ht).1
    refine ⟨ht_prime, ?_⟩
    intro ht2
    have htM : t ∈ M.primeFactors := by
      rw [hpf]
      exact Finset.mem_union_right _ ht
    have htd : t ∣ M := (Nat.mem_primeFactors.mp htM).2.1
    have h2M : 2 ∣ M := by
      simpa [ht2] using htd
    have hmod : M % 2 = 1 := Nat.odd_iff.mp hodd
    rcases h2M with ⟨k, hk⟩
    omega
  have hinf : ({p : ℕ | Nat.Prime p ∧ p ≠ 2} : Set ℕ).Infinite := by
    have hdiff := Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    convert hdiff using 1
    ext p
    simp
  have hsum_le :
      (∑ t ∈ X.primeFactors, (t : ℚ)⁻¹)
        ≤ ∑ i ∈ Finset.range 1411,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := by
    exact sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf
      (fun x hx => Nat.Prime.pos hx.1) 1411 X.primeFactors hcardX hodd_prime
  have hlt_chain :
      (∑ t ∈ X.primeFactors, (t : ℚ)⁻¹) < 2 - 4 / 981075 :=
    lt_of_le_of_lt hsum_le sum_inv_odd_prime_range_1411_lt
  have hcof := giuga_cofactor_recip_identity M r hM hsq hr h
  have hcof' :
      (∑ t ∈ X.primeFactors, (t : ℚ)⁻¹) = 2 - (r : ℚ)⁻¹ - 4 / (M : ℚ) := by
    rw [← hXdef] at hcof
    exact hcof
  have hgoal : 2 - (r : ℚ)⁻¹ - 4 / (M : ℚ) < 2 - 4 / 981075 := by
    rw [← hcof']
    exact hlt_chain
  linarith
-- simp.AI include end: giuga_branch_card1412_q_upper

-- simp.AI include begin: giuga_card_upper_from_gap sha256=29e59d663ea87f8a71817c027d1dd0894ed1389830b3b5d344b2c33f85d4dc9e
-- simp.AI include begin: giuga_branch_card_ge_1412 sha256=e383bdc8b43bb473e69df190e01aeec9126e3b67ba560e8ae283342ca8482b34
-- simp.AI include begin: giuga_branch_card_gt_of_envelope sha256=08c765bc85341506835033502cdedd53d0880d52435b7f024680ed9a3701ff72
-- giuga_branch_card_gt_of_envelope: envelope squeeze corollary

-- simp.AI include begin: giuga_branch_rank_envelope sha256=bb072c9443e5eb9ac1a791a4cc4043a128d0b96f031a7ec2788777421276d62d
-- Numeric kill criterion: card*(card+1) <= 15 + 4/(2 - S_K) for any envelope S_K < 2.

-- simp.AI include begin: giuga_branch_M_upper_of_recip_ceiling sha256=cbdc09882dba8c452cf7b9476c3ffb845fbc2d40dd9d4da3cd1a7e59a765799a
-- Upper bound bridge: any strict reciprocal ceiling S < 2 caps M by 4/(2-S).

-- simp.AI include begin: giuga_branch_recip_sum_bound sha256=078429da3265c8acec33a4af15055c114f1acf75a32ef89676000ec25fe18e95
theorem giuga_branch_recip_sum_bound (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) = 2 - 4 / (M : ℚ) := by
  have hM0 : (M : ℚ) ≠ 0 := by
    have hpos : 0 < M := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)
  have hcast : ((∑ q ∈ M.primeFactors, M / q : ℕ) : ℚ)
      = ∑ q ∈ M.primeFactors, (M : ℚ) / (q : ℚ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hqpos : (0 : ℕ) < q := (Nat.prime_of_mem_primeFactors hq).pos
    exact Nat.cast_div (Nat.dvd_of_mem_primeFactors hq) (by positivity)
  have hdiv : (∑ q ∈ M.primeFactors, (M : ℚ) / (q : ℚ))
      = (M : ℚ) * ∑ q ∈ M.primeFactors, (q : ℚ)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by rw [div_eq_mul_inv])
  have hrhs : ((∑ q ∈ M.primeFactors, M / q : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
    rw [h, Nat.cast_sub (by omega : 4 ≤ 2 * M)]
    push_cast
    ring
  have hsum : (M : ℚ) * (∑ q ∈ M.primeFactors, (q : ℚ)⁻¹) = 2 * (M : ℚ) - 4 := by
    rw [← hdiv, ← hcast, hrhs]
  have h1 : (∑ q ∈ M.primeFactors, (q : ℚ)⁻¹) = (2 * (M : ℚ) - 4) / (M : ℚ) := by
    rw [eq_div_iff hM0, mul_comm]
    exact hsum
  rw [h1]
  field_simp
-- simp.AI include end: giuga_branch_recip_sum_bound
theorem giuga_branch_M_upper_of_recip_ceiling (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (S : ℚ) (hle : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) ≤ S) (hS2 : S < 2) :
    (M : ℚ) ≤ 4 / (2 - S) := by
  have hsum := giuga_branch_recip_sum_bound M hM hsq h
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hden : 0 < 2 - S := by linarith
  have h4 : (4 : ℚ) / (M : ℚ) = 2 - ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ := by
    rw [hsum]; ring
  have h2 : 2 - S ≤ (4 : ℚ) / (M : ℚ) := by
    rw [h4]; linarith
  have hmul : (M : ℚ) * (2 - S) ≤ 4 := by
    have hstep := mul_le_mul_of_nonneg_left h2 (le_of_lt hMpos)
    have h4M : (M : ℚ) * ((4 : ℚ) / (M : ℚ)) = 4 := by field_simp
    linarith [hstep, h4M]
  rw [le_div_iff₀ hden]
  exact hmul
-- simp.AI include end: giuga_branch_M_upper_of_recip_ceiling

-- simp.AI include begin: giuga_profile_rank_bound sha256=1dfd4da3c362ee7c99ca414e4c8c52e22a32f22bb6a2a18bd2c59a5bbb7b307d
-- simp.AI include begin: giuga_defect_rank_lower_bound sha256=091a673c7b1e00eab518aa608c403422462bb230b91699156c2b996b44cdc70e
-- giuga_defect_rank_lower_bound : order-indexed lower bound on the defect t_p = (M/p+4)/p
-- Because t is strictly antitone and each t q is a positive integer, the number of
-- prime factors q of M with p <= q is at most t p.

-- simp.AI include begin: giuga_profile_antitone sha256=440e7ec4d07a75b315ca0a5b9377589d41f7b4bf123b5f595001deb658e70213
-- giuga_profile_antitone : strict antitonicity of the defect profile t_p = (M/p+4)/p
theorem giuga_prime_dvd_cofactor_plus_four (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hp : p ∈ M.primeFactors)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    p ∣ (M / p + 4) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hMxp : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
  set T := ∑ q ∈ M.primeFactors.erase p, M / q with hTdef
  have hsplit : M / p + T = 2 * M - 4 := by
    rw [hTdef]
    rw [Finset.add_sum_erase M.primeFactors (fun q => M / q) hp]
    exact h
  have hT_dvd : p ∣ T := by
    rw [hTdef]
    apply Finset.dvd_sum
    intro q hq
    have hqmem : q ∈ M.primeFactors := Finset.mem_of_mem_erase hq
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hqmem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hqmem).2.1
    have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hcop : Nat.Coprime q p := (Nat.coprime_primes hq_prime hp_prime).mpr hqne
    have hqX : q ∣ M / p := by
      have hmul : q ∣ p * (M / p) := by rw [hMxp]; exact hq_dvd
      exact hcop.dvd_of_dvd_mul_left hmul
    refine ⟨(M / p) / q, ?_⟩
    conv_lhs => rw [← hMxp]
    exact Nat.mul_div_assoc p hqX
  have hp_2M : p ∣ 2 * M := by
    obtain ⟨k, hk⟩ := hp_dvd
    exact ⟨2 * k, by rw [hk]; ring⟩
  have hsub : p ∣ (2 * M - T) := Nat.dvd_sub hp_2M hT_dvd
  have h4 : 2 * M - 4 + 4 = 2 * M := Nat.sub_add_cancel (show 4 ≤ 2 * M by omega)
  have haT : (M / p + 4) + T = 2 * M := by
    calc (M / p + 4) + T = (M / p + T) + 4 := by ring
      _ = (2 * M - 4) + 4 := by rw [hsplit]
      _ = 2 * M := h4
  have heq2 : M / p + 4 = 2 * M - T := by
    rw [← haT, Nat.add_sub_cancel_right]
  rw [heq2]
  exact hsub

theorem giuga_prime_dvd_cofactor_add_four (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    ∀ p ∈ M.primeFactors, p ∣ (M / p + 4) := by
  intro p hp
  exact giuga_prime_dvd_cofactor_plus_four M p hM hsq hp hderiv

theorem giuga_profile_antitone (M p q : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4)
    (hp : p ∈ M.primeFactors) (hq : q ∈ M.primeFactors) (hpq : p < q) :
    (M / q + 4) / q < (M / p + 4) / p := by
  have hpdiv : p ∣ (M / p + 4) :=
    giuga_prime_dvd_cofactor_add_four M hsq hM hderiv p hp
  have hqdiv : q ∣ (M / q + 4) :=
    giuga_prime_dvd_cofactor_add_four M hsq hM hderiv q hq
  have hptp : p * ((M / p + 4) / p) = M / p + 4 := by
    rw [mul_comm]; exact Nat.div_mul_cancel hpdiv
  have hqtq : q * ((M / q + 4) / q) = M / q + 4 := by
    rw [mul_comm]; exact Nat.div_mul_cancel hqdiv
  have hp2 : 0 < p :=
    lt_of_lt_of_le (by norm_num) (Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp))
  have hle : M / q + 4 ≤ M / p + 4 :=
    Nat.add_le_add_right (Nat.div_le_div_left hpq.le hp2) 4
  have htqpos : 0 < (M / q + 4) / q := by
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    rw [h0, mul_zero] at hqtq
    exact absurd hqtq.symm (Nat.succ_ne_zero (M / q + 3))
  have hA : (p + 1) * ((M / q + 4) / q) ≤ q * ((M / q + 4) / q) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpq)
  have hB : q * ((M / q + 4) / q) ≤ p * ((M / p + 4) / p) := by
    rw [hqtq, hptp]; exact hle
  have hchain : (p + 1) * ((M / q + 4) / q) ≤ p * ((M / p + 4) / p) :=
    le_trans hA hB
  have hexp : (p + 1) * ((M / q + 4) / q) =
      p * ((M / q + 4) / q) + (M / q + 4) / q := by ring
  rw [hexp] at hchain
  exact Nat.lt_of_mul_lt_mul_left
    (lt_of_lt_of_le (Nat.lt_add_of_pos_right htqpos) hchain)
-- simp.AI include end: giuga_profile_antitone

-- simp.AI include begin: giuga_prime_dvd_cofactor_add_four sha256=132ba86bff4cebf54a85569c5ce730c58ee5344b09b1d443e92a150a4fbf10b9
-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
-- simp.AI include end: giuga_prime_dvd_cofactor_add_four

theorem giuga_defect_rank_lower_bound (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4)
    (p : ℕ) (hp : p ∈ M.primeFactors) :
    (M.primeFactors.filter (fun q => p ≤ q)).card ≤ (M / p + 4) / p := by
  set f : Finset ℕ := M.primeFactors.filter (fun q => p ≤ q) with hf
  set t : ℕ → ℕ := fun q => (M / q + 4) / q with ht
  have hqpos : ∀ q ∈ M.primeFactors, 1 ≤ t q := by
    intro q hq
    have hdvd : q ∣ M / q + 4 := giuga_prime_dvd_cofactor_add_four M hsq hM hderiv q hq
    have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hq2 : 0 < q := hqprime.pos
    have hpos : 0 < M / q + 4 :=
      lt_of_lt_of_le (by norm_num : (0:ℕ) < 4) (Nat.le_add_left 4 (M / q))
    have hle : q ≤ M / q + 4 := Nat.le_of_dvd hpos hdvd
    show 1 ≤ (M / q + 4) / q
    rw [Nat.le_div_iff_mul_le hq2]
    simpa using hle
  have hftp : ∀ q ∈ f, t q ≤ t p := by
    intro q hq
    obtain ⟨hqm, hpq⟩ := Finset.mem_filter.mp hq
    rcases lt_or_ge p q with hlt | hge
    · show (M / q + 4) / q ≤ (M / p + 4) / p
      exact le_of_lt (giuga_profile_antitone M p q hM hsq hderiv hp hqm hlt)
    · have hqp : q = p := le_antisymm hge hpq
      simpa [hqp]
  have hinj : Set.InjOn t (f : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a ∈ f := Finset.mem_coe.mp ha
    have hb' : b ∈ f := Finset.mem_coe.mp hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ham, _⟩ := Finset.mem_filter.mp ha'
      obtain ⟨hbm, _⟩ := Finset.mem_filter.mp hb'
      have h1 : t b < t a := by
        show (M / b + 4) / b < (M / a + 4) / a
        exact giuga_profile_antitone M a b hM hsq hderiv ham hbm hlt
      rw [hab] at h1
      exact lt_irrefl _ h1
    · obtain ⟨ham, _⟩ := Finset.mem_filter.mp ha'
      obtain ⟨hbm, _⟩ := Finset.mem_filter.mp hb'
      have h1 : t a < t b := by
        show (M / a + 4) / a < (M / b + 4) / b
        exact giuga_profile_antitone M b a hM hsq hderiv hbm ham hgt
      rw [hab] at h1
      exact lt_irrefl _ h1
  have hsub : f.image t ⊆ Finset.Icc 1 (t p) := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨hqpos q (Finset.mem_filter.mp hq).1, hftp q hq⟩
  have h1 : f.card = (f.image t).card := (Finset.card_image_of_injOn hinj).symm
  have h2 : (f.image t).card ≤ (Finset.Icc 1 (t p)).card := Finset.card_le_card hsub
  have h3 : 1 ≤ t p := hqpos p hp
  have h4 : (Finset.Icc 1 (t p)).card = t p := by
    rw [Nat.card_Icc]
    omega
  have h5 : f.card ≤ t p := by omega
  simpa [ht] using h5
-- simp.AI include end: giuga_defect_rank_lower_bound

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
def invDiff (j : ℕ) : ℚ := (1 : ℚ) / (j : ℚ) - 1 / ((j : ℚ) + 1)

theorem rank_sum_pair (S : Finset ℕ) :
    (∑ p ∈ S, (S.filter (fun q => p ≤ q)).card) * 2 = S.card * (S.card + 1) := by
  have hprod1 : (∑ t ∈ S.product S, (if t.1 ≤ t.2 then (1 : ℕ) else 0))
      = ∑ p ∈ S, ∑ q ∈ S, (if p ≤ q then (1 : ℕ) else 0) :=
    Finset.sum_product S S (fun t : ℕ × ℕ => if t.1 ≤ t.2 then (1 : ℕ) else 0)
  have hprod2 : (∑ t ∈ S.product S, (if t.2 ≤ t.1 then (1 : ℕ) else 0))
      = ∑ p ∈ S, ∑ q ∈ S, (if q ≤ p then (1 : ℕ) else 0) :=
    Finset.sum_product S S (fun t : ℕ × ℕ => if t.2 ≤ t.1 then (1 : ℕ) else 0)
  have hA : (∑ p ∈ S, (S.filter (fun q => p ≤ q)).card)
      = ∑ p ∈ S, ∑ q ∈ S, (if p ≤ q then (1 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact Finset.card_filter (p := fun q => p ≤ q) (s := S)
  have hB : (∑ p ∈ S, (S.filter (fun q => q ≤ p)).card)
      = ∑ p ∈ S, ∑ q ∈ S, (if q ≤ p then (1 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact Finset.card_filter (p := fun q => q ≤ p) (s := S)
  have hBeq : (∑ p ∈ S, ∑ q ∈ S, (if q ≤ p then (1 : ℕ) else 0))
      = ∑ p ∈ S, ∑ q ∈ S, (if p ≤ q then (1 : ℕ) else 0) := by
    rw [Finset.sum_comm]
  have hterm : ∀ a b : ℕ,
      ((if a ≤ b then (1 : ℕ) else 0) + (if b ≤ a then (1 : ℕ) else 0))
      = 1 + (if a = b then (1 : ℕ) else 0) := by
    intro a b
    by_cases h1 : a ≤ b
    · by_cases h2 : b ≤ a
      · have heq : a = b := le_antisymm h1 h2
        simp [h1, h2, heq]
      · have hne : a ≠ b := by intro h; exact h2 (le_of_eq h.symm)
        simp [h1, h2, hne]
    · have hba : b ≤ a := le_of_lt (lt_of_not_ge h1)
      have hne : a ≠ b := by intro h; exact h1 (le_of_eq h)
      simp [h1, hba, hne]
  have hdiag : (∑ p ∈ S, ∑ q ∈ S, (if p = q then (1 : ℕ) else 0)) = S.card := by
    have hinner : ∀ a ∈ S, (∑ q ∈ S, (if a = q then (1 : ℕ) else 0)) = 1 := by
      intro a ha
      have hite := Finset.sum_ite_eq (s := S) (a := a) (b := fun _ : ℕ => (1 : ℕ))
      rw [hite]
      simp [ha]
    rw [Finset.sum_congr rfl hinner]
    simp
  have hsumN : (∑ p ∈ S, ∑ q ∈ S, (if p ≤ q then (1 : ℕ) else 0))
      + (∑ p ∈ S, ∑ q ∈ S, (if q ≤ p then (1 : ℕ) else 0)) = S.card * S.card + S.card := by
    rw [← Finset.sum_add_distrib]
    have inner : ∀ p ∈ S, (∑ q ∈ S, (if p ≤ q then (1 : ℕ) else 0))
        + (∑ q ∈ S, (if q ≤ p then (1 : ℕ) else 0))
        = ∑ q ∈ S, (1 + (if p = q then (1 : ℕ) else 0)) := by
      intro p hp
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      exact hterm p q
    rw [Finset.sum_congr rfl inner]
    have hsplit1 : (∑ p ∈ S, ∑ q ∈ S, (1 + (if p = q then (1 : ℕ) else 0)))
        = ∑ p ∈ S, ((∑ q ∈ S, (1 : ℕ)) + (∑ q ∈ S, (if p = q then (1 : ℕ) else 0))) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_add_distrib]
    rw [hsplit1, Finset.sum_add_distrib]
    have hconst : (∑ p ∈ S, ∑ q ∈ S, (1 : ℕ)) = S.card * S.card := by
      have hc : ∀ p ∈ S, (∑ q ∈ S, (1 : ℕ)) = S.card := by
        intro p hp
        simp
      rw [Finset.sum_congr rfl hc]
      simp
    rw [hconst, hdiag]
  have e1 : (∑ p ∈ S, (S.filter (fun q => p ≤ q)).card)
      + (∑ p ∈ S, (S.filter (fun q => q ≤ p)).card) = S.card * S.card + S.card := by
    rw [hA, hB]
    exact hsumN
  have e2 : (∑ p ∈ S, (S.filter (fun q => q ≤ p)).card)
      = (∑ p ∈ S, (S.filter (fun q => p ≤ q)).card) := by
    rw [hB, hBeq]
    exact hA.symm
  have hfin := e1
  rw [← e2] at hfin
  have hkk : S.card * S.card + S.card = S.card * (S.card + 1) := by ring
  rw [hkk] at hfin
  omega

theorem telescope_Q (n : ℕ) :
    ∑ i ∈ Finset.range n, ((1 : ℚ) / ((i : ℚ) + 1) - 1 / (((i : ℚ) + 1) + 1)) = 1 - 1 / ((n : ℚ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℚ) + 1 + 1) ≠ 0 := by positivity
    field_simp
    try ring

theorem sum_inv_diff_le_one (T : Finset ℕ) (hpos : ∀ j ∈ T, 1 ≤ j) :
    ∑ j ∈ T, invDiff j ≤ 1 := by
  set n := T.sup id with hn
  have hsub : T ⊆ (Finset.range n).image (fun i => i + 1) := by
    intro j hj
    have h1 := hpos j hj
    have h2 : j ≤ n := by
      rw [hn]
      exact Finset.le_sup (f := id) hj
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨j - 1, by omega, by omega⟩
  have hnonneg : ∀ x ∈ (Finset.range n).image (fun i => i + 1), x ∉ T →
      (0 : ℚ) ≤ invDiff x := by
    intro x hx hxT
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hkey : invDiff (i + 1) = 1 / ((i + 1 : ℕ) * ((i + 1 : ℕ) + 1)) := by
      simp only [invDiff]
      push_cast
      field_simp
      try ring
    rw [hkey]
    apply div_nonneg
    · norm_num
    · have h1 : (0 : ℚ) ≤ ((i + 1 : ℕ) : ℚ) := by positivity
      have h2 : (0 : ℚ) ≤ ((i + 1 : ℕ) : ℚ) + 1 := by positivity
      exact mul_nonneg h1 h2
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hinj : Set.InjOn (fun i : ℕ => i + 1) (↑(Finset.range n) : Set ℕ) := by
    intro i hi j hj hij
    exact Nat.succ.inj hij
  have himg : ∑ j ∈ (Finset.range n).image (fun i => i + 1), invDiff j
      = ∑ i ∈ Finset.range n, ((1 : ℚ) / ((i : ℚ) + 1) - 1 / (((i : ℚ) + 1) + 1)) := by
    have h := Finset.sum_image (s := Finset.range n) (g := fun i : ℕ => i + 1)
      (f := invDiff) hinj
    rw [h]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [invDiff]
    push_cast
    ring_nf
  rw [himg, telescope_Q n] at hle1
  have hpos2 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
  linarith

theorem term_inv_sq_odd (t : ℕ) (ht : 1 ≤ t) :
    (1 : ℚ) / (((2 * t + 1 : ℕ)) : ℚ) ^ 2
      ≤ (1 / 2) * invDiff t := by
  have hq : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have hB : (1 / 2 : ℚ) * invDiff t = 1 / (2 * (t : ℚ) * ((t : ℚ) + 1)) := by
    simp only [invDiff]
    have h1 : (t : ℚ) ≠ 0 := by positivity
    have h2 : (t : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    try ring
  rw [hB]
  have hBpos : (0 : ℚ) < 2 * (t : ℚ) * ((t : ℚ) + 1) := by
    have : (0 : ℚ) < (t : ℚ) := by linarith
    positivity
  have hBA : 2 * (t : ℚ) * ((t : ℚ) + 1) ≤ (((2 * t + 1 : ℕ)) : ℚ) ^ 2 := by
    push_cast
    nlinarith [hq]
  exact one_div_le_one_div_of_le hBpos hBA

theorem sum_inv_sq_odd_card (S : Finset ℕ) (hodd : ∀ p ∈ S, Odd p) (h3 : ∀ p ∈ S, 3 ≤ p) :
    ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / 2 := by
  set g : ℕ → ℕ := fun p => (p - 1) / 2 with hg
  have hstep : ∀ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 ≤ (1 / 2) * invDiff (g p) := by
    intro p hp
    obtain ⟨t, ht⟩ := hodd p hp
    have h3p := h3 p hp
    have hpe : p = 2 * t + 1 := by omega
    have hgp : g p = t := by
      simp only [hg]
      omega
    rw [hgp, hpe]
    exact term_inv_sq_odd t (by omega)
  have hinj : Set.InjOn g (↑S : Set ℕ) := by
    intro p hp q hq hpq
    obtain ⟨a, ha⟩ := hodd p hp
    obtain ⟨b, hb⟩ := hodd q hq
    have h1 : g p = a := by simp only [hg]; omega
    have h2 : g q = b := by simp only [hg]; omega
    rw [h1, h2] at hpq
    omega
  have hposg : ∀ j ∈ S.image g, 1 ≤ j := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨a, ha⟩ := hodd p hp
    have h3p := h3 p hp
    simp only [hg]
    omega
  have hbound := sum_inv_diff_le_one (S.image g) hposg
  have hsum1 : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2
      ≤ (1 / 2) * ∑ j ∈ S.image g, invDiff j := by
    calc ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2
        ≤ ∑ p ∈ S, (1 / 2) * invDiff (g p) := Finset.sum_le_sum hstep
      _ = (1 / 2) * ∑ p ∈ S, invDiff (g p) := by rw [Finset.mul_sum]
      _ = (1 / 2) * ∑ j ∈ S.image g, invDiff j := by
            congr 1
            have h := Finset.sum_image (s := S) (g := g) (f := invDiff) hinj
            exact h.symm
  calc ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2
      ≤ (1 / 2) * ∑ j ∈ S.image g, invDiff j := hsum1
    _ ≤ (1 / 2) * 1 := by
          apply mul_le_mul_of_nonneg_left hbound
          norm_num
    _ = 1 / 2 := by norm_num

theorem giuga_profile_rank_bound (M : ℕ) (hodd : Odd M) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ r ∈ M.primeFactors, M / r) = 2 * M - 4) :
    M.primeFactors.card * (M.primeFactors.card + 1) ≤ M + 15 := by
  have hoddp : ∀ p ∈ M.primeFactors, Odd p := by
    intro p hp
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h
      subst h
      exact hodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact hpr.odd_of_ne_two hp2
  have h3 : ∀ p ∈ M.primeFactors, 3 ≤ p := by
    intro p hp
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    obtain ⟨a, ha⟩ := hoddp p hp
    have := hpr.two_le
    omega
  have hS2 := sum_inv_sq_odd_card M.primeFactors hoddp h3
  have hle2 : ∑ p ∈ M.primeFactors, (M.primeFactors.filter (fun q => p ≤ q)).card
      ≤ ∑ p ∈ M.primeFactors, (M / p + 4) / p :=
    Finset.sum_le_sum (fun p hp => giuga_defect_rank_lower_bound M hM hsq hderiv p hp)
  have hQ1 : ((∑ p ∈ M.primeFactors, (M.primeFactors.filter (fun q => p ≤ q)).card) : ℚ)
      ≤ ∑ p ∈ M.primeFactors, (((M / p + 4) / p : ℕ) : ℚ) := by
    exact_mod_cast hle2
  have hQ2 : ∑ p ∈ M.primeFactors, (((M / p + 4) / p : ℕ) : ℚ)
      ≤ ∑ p ∈ M.primeFactors, (((M / p + 4 : ℕ) : ℚ) / (p : ℚ)) :=
    Finset.sum_le_sum (fun p hp => Nat.cast_div_le (α := ℚ))
  have hpt : ∀ p ∈ M.primeFactors,
      (((M / p + 4 : ℕ) : ℚ) / (p : ℚ))
        = (M : ℚ) * ((1 : ℚ) / (p : ℚ) ^ 2) + 4 * ((1 : ℚ) / (p : ℚ)) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hp0 : (0 : ℚ) < (p : ℚ) := by
      have hp2 : 2 ≤ p := hpr.two_le
      exact_mod_cast (show 0 < p by omega)
    have hpne : (p : ℚ) ≠ 0 := ne_of_gt hp0
    have hcast : ((M / p : ℕ) : ℚ) = (M : ℚ) / (p : ℚ) := Nat.cast_div hdvd hpne
    push_cast
    rw [hcast]
    field_simp
    try ring
  have hQ3 : ∑ p ∈ M.primeFactors, (((M / p + 4 : ℕ) : ℚ) / (p : ℚ))
      = (M : ℚ) * (∑ p ∈ M.primeFactors, (1 : ℚ) / (p : ℚ) ^ 2)
        + 4 * (∑ p ∈ M.primeFactors, (1 : ℚ) / (p : ℚ)) := by
    rw [Finset.sum_congr rfl hpt]
    rw [Finset.sum_add_distrib]
    rw [Finset.mul_sum, Finset.mul_sum]
  have hσ : ∑ p ∈ M.primeFactors, (1 : ℚ) / (p : ℚ) = ((2 * M - 4 : ℕ) : ℚ) / (M : ℚ) := by
    have h := inv_sum_eq_div M hM hsq
    rw [hderiv] at h
    simpa [one_div] using h
  have hsubq : ((2 * M - 4 : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ 2 * M)]
    push_cast
    ring
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hMne : (M : ℚ) ≠ 0 := ne_of_gt hMpos
  have hRHS : ∑ p ∈ M.primeFactors, (((M / p + 4 : ℕ) : ℚ) / (p : ℚ))
      ≤ (M : ℚ) / 2 + 8 - 16 / (M : ℚ) := by
    rw [hQ3]
    have h1 : (M : ℚ) * (∑ p ∈ M.primeFactors, (1 : ℚ) / (p : ℚ) ^ 2) ≤ (M : ℚ) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hS2 (le_of_lt hMpos)
    have h2 : 4 * (∑ p ∈ M.primeFactors, (1 : ℚ) / (p : ℚ))
        = 4 * (((2 * M - 4 : ℕ) : ℚ) / (M : ℚ)) := by rw [hσ]
    have h3 : 4 * (((2 * M - 4 : ℕ) : ℚ) / (M : ℚ)) = 8 - 16 / (M : ℚ) := by
      rw [hsubq]
      field_simp
      try ring
    linarith [h1, h2, h3]
  have hsum2 : (∑ p ∈ M.primeFactors, (M.primeFactors.filter (fun q => p ≤ q)).card) * 2
      = M.primeFactors.card * (M.primeFactors.card + 1) := rank_sum_pair M.primeFactors
  have hchain : ((∑ p ∈ M.primeFactors, (M.primeFactors.filter (fun q => p ≤ q)).card) : ℚ) * 2
      ≤ (M : ℚ) + 16 - 32 / (M : ℚ) := by
    have hdiv : 2 * (16 / (M : ℚ)) = 32 / (M : ℚ) := by
      field_simp
      norm_num
    linarith [hQ1, hQ2, hRHS, hdiv]
  have hcast2 : ((∑ p ∈ M.primeFactors, (M.primeFactors.filter (fun q => p ≤ q)).card) : ℚ) * 2
      = ((M.primeFactors.card * (M.primeFactors.card + 1) : ℕ) : ℚ) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) (rank_sum_pair M.primeFactors)
    push_cast at h ⊢
    exact h
  have hlt : ((M.primeFactors.card * (M.primeFactors.card + 1) : ℕ) : ℚ) < (M : ℚ) + 16 := by
    have h := hchain
    rw [hcast2] at h
    have hp32 : (0 : ℚ) < 32 / (M : ℚ) := by positivity
    linarith [h, hp32]
  have hnat : M.primeFactors.card * (M.primeFactors.card + 1) < M + 16 := by
    have h2 : ((M.primeFactors.card * (M.primeFactors.card + 1) : ℕ) : ℚ)
        < ((M + 16 : ℕ) : ℚ) := by
      push_cast
      push_cast at hlt
      exact hlt
    exact_mod_cast h2
  omega
-- simp.AI include end: giuga_profile_rank_bound

-- simp.AI include begin: sum_inv_odd_prime_envelope sha256=146023e02d2c68d4ef2674de6fbc8069f050ca53dc3f20767ddd475ea4bee525
-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
theorem sum_inv_odd_prime_envelope (K : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card ≤ K) :
    ∑ p ∈ T, (p : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hT' : ∀ p ∈ T, (Nat.Prime p ∧ p ≠ 2) := fun p hp => ⟨hT p hp, h2 p hp⟩
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos T.card T rfl hT'
  have h2le : ∑ i ∈ Finset.range T.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range K,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  linarith
-- simp.AI include end: sum_inv_odd_prime_envelope
theorem giuga_branch_rank_envelope (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (K : ℕ) (hK : M.primeFactors.card ≤ K)
    (hS : (∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) < 2) :
    (M.primeFactors.card : ℚ) * (M.primeFactors.card + 1) ≤
      15 + 4 / (2 - ∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) := by
  have hnot2 : ¬ (2 ∣ M) := by
    intro hd
    rcases hd with ⟨m, hm⟩
    rcases hodd with ⟨k, hk⟩
    omega
  have hT : ∀ p ∈ M.primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have h2 : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hpe
    apply hnot2
    rw [hpe] at hp
    exact Nat.dvd_of_mem_primeFactors hp
  have henv : (∑ p ∈ M.primeFactors, (p : ℚ)⁻¹) ≤
      ∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    sum_inv_odd_prime_envelope K M.primeFactors hT h2 hK
  have hub := giuga_branch_M_upper_of_recip_ceiling M hM hsq h
      (∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) henv hS
  have hrank := giuga_profile_rank_bound M hodd hsq hM h
  have hrankq : (M.primeFactors.card : ℚ) * (M.primeFactors.card + 1) ≤ (M : ℚ) + 15 := by
    have hcast : ((M.primeFactors.card * (M.primeFactors.card + 1) : ℕ) : ℚ)
        ≤ ((M + 15 : ℕ) : ℚ) := by exact_mod_cast hrank
    push_cast at hcast
    linarith
  linarith
-- simp.AI include end: giuga_branch_rank_envelope

-- simp.AI include begin: giuga_branch_card_ge_990 sha256=6f4de4d491514b880f6bd1483a2a12a71cdf669d1d02bc8bf51edfb0ca8069be
-- simp.AI include begin: giuga_branch_card_ge_989 sha256=5ede23db018ff3469b08efc9d9e6e58940c19551621430ad16215dd9090ede7e
set_option maxHeartbeats 3000000

-- simp.AI include begin: sum_inv_odd_prime_envelope sha256=146023e02d2c68d4ef2674de6fbc8069f050ca53dc3f20767ddd475ea4bee525
-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
set_option maxHeartbeats 100000000

-- simp.AI include begin: sum_inv_odd_prime_range_138_lt sha256=5d997241d9d43f93ec371b0667ff01f03be8eeb552c206b2e7514b872655122a
theorem nth_of_count_138 (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

set_option maxRecDepth 200000 in set_option maxHeartbeats 3000000 in
theorem sum_inv_odd_prime_range_138_lt :
    ∑ i ∈ Finset.range 138,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 5 / 3 - 4 / ((3 : ℚ) ^ 78) := by
  have e0 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 0 = 3 :=
    nth_of_count_138 _ 0 3 (by norm_num) (by decide)
  have e1 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1 = 5 :=
    nth_of_count_138 _ 1 5 (by norm_num) (by decide)
  have e2 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 2 = 7 :=
    nth_of_count_138 _ 2 7 (by norm_num) (by decide)
  have e3 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 3 = 11 :=
    nth_of_count_138 _ 3 11 (by norm_num) (by decide)
  have e4 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 4 = 13 :=
    nth_of_count_138 _ 4 13 (by norm_num) (by decide)
  have e5 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 5 = 17 :=
    nth_of_count_138 _ 5 17 (by norm_num) (by decide)
  have e6 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 6 = 19 :=
    nth_of_count_138 _ 6 19 (by norm_num) (by decide)
  have e7 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 7 = 23 :=
    nth_of_count_138 _ 7 23 (by norm_num) (by decide)
  have e8 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 8 = 29 :=
    nth_of_count_138 _ 8 29 (by norm_num) (by decide)
  have e9 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 9 = 31 :=
    nth_of_count_138 _ 9 31 (by norm_num) (by decide)
  have e10 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 10 = 37 :=
    nth_of_count_138 _ 10 37 (by norm_num) (by decide)
  have e11 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11 = 41 :=
    nth_of_count_138 _ 11 41 (by norm_num) (by decide)
  have e12 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 12 = 43 :=
    nth_of_count_138 _ 12 43 (by norm_num) (by decide)
  have e13 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 13 = 47 :=
    nth_of_count_138 _ 13 47 (by norm_num) (by decide)
  have e14 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 14 = 53 :=
    nth_of_count_138 _ 14 53 (by norm_num) (by decide)
  have e15 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 15 = 59 :=
    nth_of_count_138 _ 15 59 (by norm_num) (by decide)
  have e16 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 16 = 61 :=
    nth_of_count_138 _ 16 61 (by norm_num) (by decide)
  have e17 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 17 = 67 :=
    nth_of_count_138 _ 17 67 (by norm_num) (by decide)
  have e18 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 18 = 71 :=
    nth_of_count_138 _ 18 71 (by norm_num) (by decide)
  have e19 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 19 = 73 :=
    nth_of_count_138 _ 19 73 (by norm_num) (by decide)
  have e20 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 20 = 79 :=
    nth_of_count_138 _ 20 79 (by norm_num) (by decide)
  have e21 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 21 = 83 :=
    nth_of_count_138 _ 21 83 (by norm_num) (by decide)
  have e22 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 22 = 89 :=
    nth_of_count_138 _ 22 89 (by norm_num) (by decide)
  have e23 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 23 = 97 :=
    nth_of_count_138 _ 23 97 (by norm_num) (by decide)
  have e24 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 24 = 101 :=
    nth_of_count_138 _ 24 101 (by norm_num) (by decide)
  have e25 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 25 = 103 :=
    nth_of_count_138 _ 25 103 (by norm_num) (by decide)
  have e26 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 26 = 107 :=
    nth_of_count_138 _ 26 107 (by norm_num) (by decide)
  have e27 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 27 = 109 :=
    nth_of_count_138 _ 27 109 (by norm_num) (by decide)
  have e28 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 28 = 113 :=
    nth_of_count_138 _ 28 113 (by norm_num) (by decide)
  have e29 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 29 = 127 :=
    nth_of_count_138 _ 29 127 (by norm_num) (by decide)
  have e30 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 30 = 131 :=
    nth_of_count_138 _ 30 131 (by norm_num) (by decide)
  have e31 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 31 = 137 :=
    nth_of_count_138 _ 31 137 (by norm_num) (by decide)
  have e32 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 32 = 139 :=
    nth_of_count_138 _ 32 139 (by norm_num) (by decide)
  have e33 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 33 = 149 :=
    nth_of_count_138 _ 33 149 (by norm_num) (by decide)
  have e34 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 34 = 151 :=
    nth_of_count_138 _ 34 151 (by norm_num) (by decide)
  have e35 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 35 = 157 :=
    nth_of_count_138 _ 35 157 (by norm_num) (by decide)
  have e36 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 36 = 163 :=
    nth_of_count_138 _ 36 163 (by norm_num) (by decide)
  have e37 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 37 = 167 :=
    nth_of_count_138 _ 37 167 (by norm_num) (by decide)
  have e38 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 38 = 173 :=
    nth_of_count_138 _ 38 173 (by norm_num) (by decide)
  have e39 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 39 = 179 :=
    nth_of_count_138 _ 39 179 (by norm_num) (by decide)
  have e40 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 40 = 181 :=
    nth_of_count_138 _ 40 181 (by norm_num) (by decide)
  have e41 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 41 = 191 :=
    nth_of_count_138 _ 41 191 (by norm_num) (by decide)
  have e42 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 42 = 193 :=
    nth_of_count_138 _ 42 193 (by norm_num) (by decide)
  have e43 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 43 = 197 :=
    nth_of_count_138 _ 43 197 (by norm_num) (by decide)
  have e44 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 44 = 199 :=
    nth_of_count_138 _ 44 199 (by norm_num) (by decide)
  have e45 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 45 = 211 :=
    nth_of_count_138 _ 45 211 (by norm_num) (by decide)
  have e46 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 46 = 223 :=
    nth_of_count_138 _ 46 223 (by norm_num) (by decide)
  have e47 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 47 = 227 :=
    nth_of_count_138 _ 47 227 (by norm_num) (by decide)
  have e48 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 48 = 229 :=
    nth_of_count_138 _ 48 229 (by norm_num) (by decide)
  have e49 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 49 = 233 :=
    nth_of_count_138 _ 49 233 (by norm_num) (by decide)
  have e50 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 50 = 239 :=
    nth_of_count_138 _ 50 239 (by norm_num) (by decide)
  have e51 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 51 = 241 :=
    nth_of_count_138 _ 51 241 (by norm_num) (by decide)
  have e52 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 52 = 251 :=
    nth_of_count_138 _ 52 251 (by norm_num) (by decide)
  have e53 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 53 = 257 :=
    nth_of_count_138 _ 53 257 (by norm_num) (by decide)
  have e54 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 54 = 263 :=
    nth_of_count_138 _ 54 263 (by norm_num) (by decide)
  have e55 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 55 = 269 :=
    nth_of_count_138 _ 55 269 (by norm_num) (by decide)
  have e56 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 56 = 271 :=
    nth_of_count_138 _ 56 271 (by norm_num) (by decide)
  have e57 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 57 = 277 :=
    nth_of_count_138 _ 57 277 (by norm_num) (by decide)
  have e58 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 58 = 281 :=
    nth_of_count_138 _ 58 281 (by norm_num) (by decide)
  have e59 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 59 = 283 :=
    nth_of_count_138 _ 59 283 (by norm_num) (by decide)
  have e60 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 60 = 293 :=
    nth_of_count_138 _ 60 293 (by norm_num) (by decide)
  have e61 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 61 = 307 :=
    nth_of_count_138 _ 61 307 (by norm_num) (by decide)
  have e62 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 62 = 311 :=
    nth_of_count_138 _ 62 311 (by norm_num) (by decide)
  have e63 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 63 = 313 :=
    nth_of_count_138 _ 63 313 (by norm_num) (by decide)
  have e64 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 64 = 317 :=
    nth_of_count_138 _ 64 317 (by norm_num) (by decide)
  have e65 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 65 = 331 :=
    nth_of_count_138 _ 65 331 (by norm_num) (by decide)
  have e66 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 66 = 337 :=
    nth_of_count_138 _ 66 337 (by norm_num) (by decide)
  have e67 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 67 = 347 :=
    nth_of_count_138 _ 67 347 (by norm_num) (by decide)
  have e68 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 68 = 349 :=
    nth_of_count_138 _ 68 349 (by norm_num) (by decide)
  have e69 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 69 = 353 :=
    nth_of_count_138 _ 69 353 (by norm_num) (by decide)
  have e70 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 70 = 359 :=
    nth_of_count_138 _ 70 359 (by norm_num) (by decide)
  have e71 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 71 = 367 :=
    nth_of_count_138 _ 71 367 (by norm_num) (by decide)
  have e72 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 72 = 373 :=
    nth_of_count_138 _ 72 373 (by norm_num) (by decide)
  have e73 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 73 = 379 :=
    nth_of_count_138 _ 73 379 (by norm_num) (by decide)
  have e74 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 74 = 383 :=
    nth_of_count_138 _ 74 383 (by norm_num) (by decide)
  have e75 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 75 = 389 :=
    nth_of_count_138 _ 75 389 (by norm_num) (by decide)
  have e76 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 76 = 397 :=
    nth_of_count_138 _ 76 397 (by norm_num) (by decide)
  have e77 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 77 = 401 :=
    nth_of_count_138 _ 77 401 (by norm_num) (by decide)
  have e78 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 78 = 409 :=
    nth_of_count_138 _ 78 409 (by norm_num) (by decide)
  have e79 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 79 = 419 :=
    nth_of_count_138 _ 79 419 (by norm_num) (by decide)
  have e80 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 80 = 421 :=
    nth_of_count_138 _ 80 421 (by norm_num) (by decide)
  have e81 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 81 = 431 :=
    nth_of_count_138 _ 81 431 (by norm_num) (by decide)
  have e82 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 82 = 433 :=
    nth_of_count_138 _ 82 433 (by norm_num) (by decide)
  have e83 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 83 = 439 :=
    nth_of_count_138 _ 83 439 (by norm_num) (by decide)
  have e84 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 84 = 443 :=
    nth_of_count_138 _ 84 443 (by norm_num) (by decide)
  have e85 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 85 = 449 :=
    nth_of_count_138 _ 85 449 (by norm_num) (by decide)
  have e86 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 86 = 457 :=
    nth_of_count_138 _ 86 457 (by norm_num) (by decide)
  have e87 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 87 = 461 :=
    nth_of_count_138 _ 87 461 (by norm_num) (by decide)
  have e88 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 88 = 463 :=
    nth_of_count_138 _ 88 463 (by norm_num) (by decide)
  have e89 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 89 = 467 :=
    nth_of_count_138 _ 89 467 (by norm_num) (by decide)
  have e90 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 90 = 479 :=
    nth_of_count_138 _ 90 479 (by norm_num) (by decide)
  have e91 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 91 = 487 :=
    nth_of_count_138 _ 91 487 (by norm_num) (by decide)
  have e92 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 92 = 491 :=
    nth_of_count_138 _ 92 491 (by norm_num) (by decide)
  have e93 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 93 = 499 :=
    nth_of_count_138 _ 93 499 (by norm_num) (by decide)
  have e94 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 94 = 503 :=
    nth_of_count_138 _ 94 503 (by norm_num) (by decide)
  have e95 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 95 = 509 :=
    nth_of_count_138 _ 95 509 (by norm_num) (by decide)
  have e96 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 96 = 521 :=
    nth_of_count_138 _ 96 521 (by norm_num) (by decide)
  have e97 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 97 = 523 :=
    nth_of_count_138 _ 97 523 (by norm_num) (by decide)
  have e98 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 98 = 541 :=
    nth_of_count_138 _ 98 541 (by norm_num) (by decide)
  have e99 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 99 = 547 :=
    nth_of_count_138 _ 99 547 (by norm_num) (by decide)
  have e100 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 100 = 557 :=
    nth_of_count_138 _ 100 557 (by norm_num) (by decide)
  have e101 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 101 = 563 :=
    nth_of_count_138 _ 101 563 (by norm_num) (by decide)
  have e102 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 102 = 569 :=
    nth_of_count_138 _ 102 569 (by norm_num) (by decide)
  have e103 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 103 = 571 :=
    nth_of_count_138 _ 103 571 (by norm_num) (by decide)
  have e104 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 104 = 577 :=
    nth_of_count_138 _ 104 577 (by norm_num) (by decide)
  have e105 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 105 = 587 :=
    nth_of_count_138 _ 105 587 (by norm_num) (by decide)
  have e106 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 106 = 593 :=
    nth_of_count_138 _ 106 593 (by norm_num) (by decide)
  have e107 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 107 = 599 :=
    nth_of_count_138 _ 107 599 (by norm_num) (by decide)
  have e108 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 108 = 601 :=
    nth_of_count_138 _ 108 601 (by norm_num) (by decide)
  have e109 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 109 = 607 :=
    nth_of_count_138 _ 109 607 (by norm_num) (by decide)
  have e110 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 110 = 613 :=
    nth_of_count_138 _ 110 613 (by norm_num) (by decide)
  have e111 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 111 = 617 :=
    nth_of_count_138 _ 111 617 (by norm_num) (by decide)
  have e112 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 112 = 619 :=
    nth_of_count_138 _ 112 619 (by norm_num) (by decide)
  have e113 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 113 = 631 :=
    nth_of_count_138 _ 113 631 (by norm_num) (by decide)
  have e114 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 114 = 641 :=
    nth_of_count_138 _ 114 641 (by norm_num) (by decide)
  have e115 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 115 = 643 :=
    nth_of_count_138 _ 115 643 (by norm_num) (by decide)
  have e116 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 116 = 647 :=
    nth_of_count_138 _ 116 647 (by norm_num) (by decide)
  have e117 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 117 = 653 :=
    nth_of_count_138 _ 117 653 (by norm_num) (by decide)
  have e118 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 118 = 659 :=
    nth_of_count_138 _ 118 659 (by norm_num) (by decide)
  have e119 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 119 = 661 :=
    nth_of_count_138 _ 119 661 (by norm_num) (by decide)
  have e120 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 120 = 673 :=
    nth_of_count_138 _ 120 673 (by norm_num) (by decide)
  have e121 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 121 = 677 :=
    nth_of_count_138 _ 121 677 (by norm_num) (by decide)
  have e122 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 122 = 683 :=
    nth_of_count_138 _ 122 683 (by norm_num) (by decide)
  have e123 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 123 = 691 :=
    nth_of_count_138 _ 123 691 (by norm_num) (by decide)
  have e124 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 124 = 701 :=
    nth_of_count_138 _ 124 701 (by norm_num) (by decide)
  have e125 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 125 = 709 :=
    nth_of_count_138 _ 125 709 (by norm_num) (by decide)
  have e126 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 126 = 719 :=
    nth_of_count_138 _ 126 719 (by norm_num) (by decide)
  have e127 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 127 = 727 :=
    nth_of_count_138 _ 127 727 (by norm_num) (by decide)
  have e128 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 128 = 733 :=
    nth_of_count_138 _ 128 733 (by norm_num) (by decide)
  have e129 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 129 = 739 :=
    nth_of_count_138 _ 129 739 (by norm_num) (by decide)
  have e130 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 130 = 743 :=
    nth_of_count_138 _ 130 743 (by norm_num) (by decide)
  have e131 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 131 = 751 :=
    nth_of_count_138 _ 131 751 (by norm_num) (by decide)
  have e132 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 132 = 757 :=
    nth_of_count_138 _ 132 757 (by norm_num) (by decide)
  have e133 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 133 = 761 :=
    nth_of_count_138 _ 133 761 (by norm_num) (by decide)
  have e134 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 134 = 769 :=
    nth_of_count_138 _ 134 769 (by norm_num) (by decide)
  have e135 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 135 = 773 :=
    nth_of_count_138 _ 135 773 (by norm_num) (by decide)
  have e136 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 136 = 787 :=
    nth_of_count_138 _ 136 787 (by norm_num) (by decide)
  have e137 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137 = 797 :=
    nth_of_count_138 _ 137 797 (by norm_num) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [e137, e136, e135, e134, e133, e132, e131, e130, e129, e128, e127, e126, e125,
      e124, e123, e122, e121, e120, e119, e118, e117, e116, e115, e114, e113, e112,
      e111, e110, e109, e108, e107, e106, e105, e104, e103, e102, e101, e100, e99, e98,
      e97, e96, e95, e94, e93, e92, e91, e90, e89, e88, e87, e86, e85, e84, e83, e82,
      e81, e80, e79, e78, e77, e76, e75, e74, e73, e72, e71, e70, e69, e68, e67, e66,
      e65, e64, e63, e62, e61, e60, e59, e58, e57, e56, e55, e54, e53, e52, e51, e50,
      e49, e48, e47, e46, e45, e44, e43, e42, e41, e40, e39, e38, e37, e36, e35, e34,
      e33, e32, e31, e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18,
      e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0]
  norm_num
-- simp.AI include end: sum_inv_odd_prime_range_138_lt
def spList : List ℕ := (List.range 85).map (fun i => i + 2)

def smallOK (n : ℕ) : Bool :=
  decide (2 ≤ n) && spList.all (fun p => decide (n % p ≠ 0 ∨ n = p))

def rfast (n : ℕ) : Prop :=
  (n ≤ 7411 ∧ smallOK n = true ∧ n ≠ 2) ∨ (7411 < n ∧ Nat.Prime n ∧ n ≠ 2)

instance rfastDecidable (n : ℕ) : Decidable (rfast n) := by
  unfold rfast
  infer_instance

theorem spList_bounds {p : ℕ} (hp : p ∈ spList) : 2 ≤ p ∧ p ≤ 86 := by
  unfold spList at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  omega

theorem spList_mem {p : ℕ} (h2 : 2 ≤ p) (h86 : p ≤ 86) : p ∈ spList := by
  unfold spList
  rw [List.mem_map]
  exact ⟨p - 2, List.mem_range.mpr (by omega), by omega⟩

theorem smallOK_of_prime {n : ℕ} (hn : Nat.Prime n) : smallOK n = true := by
  unfold smallOK
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  refine ⟨hn.two_le, ?_⟩
  intro p hp
  rw [decide_eq_true_iff]
  obtain ⟨hp2, hp86⟩ := spList_bounds hp
  by_cases hpn : n = p
  · exact Or.inr hpn
  · left
    intro hmod
    have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have h1 : p = 1 ∨ p = n := (Nat.dvd_prime hn).mp hdvd
    rcases h1 with h | h
    · omega
    · exact hpn h.symm

theorem prime_of_smallOK {n : ℕ} (hn : n ≤ 7411) (h : smallOK n = true) : Nat.Prime n := by
  rw [Nat.prime_def_lt]
  unfold smallOK at h
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  refine ⟨h2, ?_⟩
  have key : ∀ q : ℕ, 2 ≤ q → q ≤ 86 → q ∣ n → q ≠ n → False := by
    intro q hq2 hq86 hqdvd hqne
    have hmem : q ∈ spList := spList_mem hq2 hq86
    have hcond := hall q hmem
    rw [decide_eq_true_iff] at hcond
    rcases hcond with hmod | heq
    · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hqdvd)
    · exact hqne heq.symm
  intro m hmlt hmdvd
  by_contra hm1
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hmdvd
    have hzero : n = 0 := Nat.eq_zero_of_zero_dvd hmdvd
    omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 from hm1)
  have hpdm : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
  have pdvd : p ∣ n := dvd_trans hpdvd hmdvd
  have plt : p < n := lt_of_le_of_lt hpdm hmlt
  have hp2 : 2 ≤ p := hpprime.two_le
  by_cases hp86 : p ≤ 86
  · exact key p hp2 hp86 pdvd (by omega)
  · have hp87 : 87 ≤ p := by omega
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' pdvd
    have hdiv2 : 2 ≤ n / p := by
      have hpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) pdvd) hpprime.pos
      by_contra hlt
      have h1 : n / p = 1 := by omega
      rw [h1, mul_one] at hmul
      omega
    have hdiv86 : n / p ≤ 86 := by
      have hle : 87 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right (n / p) hp87
      rw [hmul] at hle
      omega
    obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd (show n / p ≠ 1 by omega)
    have hq2 : 2 ≤ q := hqprime.two_le
    have hqle : q ≤ n / p := Nat.le_of_dvd (by omega) hqdvd
    have hq86 : q ≤ 86 := le_trans hqle hdiv86
    have hqdn : q ∣ n := by
      obtain ⟨k, hk⟩ := hqdvd
      exact ⟨p * k, by rw [← hmul, hk]; ring⟩
    have hqne : q ≠ n := by
      have hlt : n / p < n := Nat.div_lt_self (by omega) hpprime.one_lt
      omega
    exact key q hq2 hq86 hqdn hqne

theorem rfast_iff (n : ℕ) : rfast n ↔ Nat.Prime n ∧ n ≠ 2 := by
  unfold rfast
  by_cases hn : n ≤ 7411
  · constructor
    · rintro (⟨_, h, hne⟩ | ⟨hgt, _⟩)
      · exact ⟨prime_of_smallOK hn h, hne⟩
      · omega
    · rintro ⟨hp, hne⟩
      exact Or.inl ⟨hn, smallOK_of_prime hp, hne⟩
  · constructor
    · rintro (⟨hle, _⟩ | ⟨_, hp, hne⟩)
      · omega
      · exact ⟨hp, hne⟩
    · rintro ⟨hp, hne⟩
      exact Or.inr ⟨by omega, hp, hne⟩

theorem goal_pred_inf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  rw [hset]
  exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)

theorem rfast_inf : (Set.ofPred rfast).Infinite := by
  have hset : Set.ofPred rfast = Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) := by
    ext n
    simp only [Set.mem_ofPred_eq]
    exact rfast_iff n
  rw [hset]
  exact goal_pred_inf

theorem count_eq_fast (a : ℕ) :
    Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) a = Nat.count rfast a := by
  induction a with
  | zero => rfl
  | succ n ih =>
      rw [Nat.count_succ, Nat.count_succ, ih]
      by_cases h : rfast n
      · rw [if_pos h, if_pos ((rfast_iff n).mp h)]
      · rw [if_neg h, if_neg (fun hh => h ((rfast_iff n).mpr hh))]

theorem nth_eq_fast (k : ℕ) :
    Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) k = Nat.nth rfast k := by
  apply le_antisymm
  · have h1 : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)
        (Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) k) ≤ k :=
      (Nat.count_le_iff_le_nth goal_pred_inf).mpr le_rfl
    rw [count_eq_fast] at h1
    exact (Nat.count_le_iff_le_nth rfast_inf).mp h1
  · have h1 : Nat.count rfast (Nat.nth rfast k) ≤ k :=
      (Nat.count_le_iff_le_nth rfast_inf).mpr le_rfl
    rw [← count_eq_fast] at h1
    exact (Nat.count_le_iff_le_nth goal_pred_inf).mp h1

noncomputable def opnth (i : ℕ) : ℕ := Nat.nth rfast i
noncomputable def invnth (i : ℕ) : ℚ := ((opnth i : ℕ) : ℚ)⁻¹

def blkA (j : ℕ) : ℕ :=
  match j with
  | 0 => 809 | 1 => 1151 | 2 => 1511 | 3 => 1889 | 4 => 2287 | 5 => 2687
  | _ => 809

def blkB (j : ℕ) : ℕ :=
  match j with
  | 0 => 3079 | 1 => 3907 | 2 => 4751 | 3 => 5639 | 4 => 6473
  | _ => 3079

theorem nth_fact (i m : ℕ) (hc : Nat.count rfast m = i) (hm : rfast m) : opnth i = m := by
  show Nat.nth rfast i = m
  rw [← hc]
  exact Nat.nth_count hm

theorem sum_nth_block_le (a len c : ℕ) (hc : 0 < c) (hca : c ≤ opnth a) :
    ∑ i ∈ Finset.range len, invnth (a + i) ≤ (len : ℚ) / c := by
  calc ∑ i ∈ Finset.range len, invnth (a + i)
      ≤ ∑ i ∈ Finset.range len, (c : ℚ)⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        have h1 : c ≤ opnth (a + i) :=
          le_trans hca (Nat.nth_monotone rfast_inf (by omega))
        have h2 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
        show ((opnth (a + i) : ℕ) : ℚ)⁻¹ ≤ (c : ℚ)⁻¹
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le h2 (by exact_mod_cast h1)
    _ = (len : ℚ) / c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem sum_range_split_blocks (f : ℕ → ℚ) (a c : ℕ) :
    ∀ m : ℕ, ∑ i ∈ Finset.range (a + c * m), f i
      = ∑ i ∈ Finset.range a, f i
        + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range c, f (a + c * j + i) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      have hA : a + c * (m + 1) = (a + c * m) + c := by ring
      rw [hA]
      rw [Finset.sum_range_add f (a + c * m) c, ih, Finset.sum_range_succ]
      rw [add_assoc]

theorem sum_inv_odd_prime_range_988_lt :
    ∑ i ∈ Finset.range 988,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 2 - 1 / 1000 := by
  have hconv : ∀ i : ℕ,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ = invnth i := by
    intro i
    show ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      = ((Nat.nth rfast i : ℕ) : ℚ)⁻¹
    rw [nth_eq_fast]
  have hgoalsum : ∑ i ∈ Finset.range 988,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      = ∑ i ∈ Finset.range 988, invnth i :=
    Finset.sum_congr rfl (fun i _ => hconv i)
  rw [hgoalsum]
  have e0 : opnth 138 = 809 := nth_fact 138 809 (by decide) (by decide)
  have e1 : opnth 188 = 1151 := nth_fact 188 1151 (by decide) (by decide)
  have e2 : opnth 238 = 1511 := nth_fact 238 1511 (by decide) (by decide)
  have e3 : opnth 288 = 1889 := nth_fact 288 1889 (by decide) (by decide)
  have e4 : opnth 338 = 2287 := nth_fact 338 2287 (by decide) (by decide)
  have e5 : opnth 388 = 2687 := nth_fact 388 2687 (by decide) (by decide)
  have e6 : opnth 438 = 3079 := nth_fact 438 3079 (by decide) (by decide)
  have e7 : opnth 538 = 3907 := nth_fact 538 3907 (by decide) (by decide)
  have e8 : opnth 638 = 4751 := nth_fact 638 4751 (by decide) (by decide)
  have e9 : opnth 738 = 5639 := nth_fact 738 5639 (by decide) (by decide)
  have e10 : opnth 838 = 6473 := nth_fact 838 6473 (by decide) (by decide)
  have e11 : opnth 938 = 7411 := nth_fact 938 7411 (by decide) (by decide)
  have hA : ∀ j : ℕ, j < 6 →
      ∑ i ∈ Finset.range 50, invnth (138 + 50 * j + i) ≤ (50 : ℚ) / blkA j := by
    intro j hj
    interval_cases j
    · simpa [blkA] using sum_nth_block_le 138 50 809 (by norm_num) (le_of_eq e0.symm)
    · simpa [blkA] using sum_nth_block_le 188 50 1151 (by norm_num) (le_of_eq e1.symm)
    · simpa [blkA] using sum_nth_block_le 238 50 1511 (by norm_num) (le_of_eq e2.symm)
    · simpa [blkA] using sum_nth_block_le 288 50 1889 (by norm_num) (le_of_eq e3.symm)
    · simpa [blkA] using sum_nth_block_le 338 50 2287 (by norm_num) (le_of_eq e4.symm)
    · simpa [blkA] using sum_nth_block_le 388 50 2687 (by norm_num) (le_of_eq e5.symm)
  have hB : ∀ j : ℕ, j < 5 →
      ∑ i ∈ Finset.range 100, invnth (438 + 100 * j + i) ≤ (100 : ℚ) / blkB j := by
    intro j hj
    interval_cases j
    · simpa [blkB] using sum_nth_block_le 438 100 3079 (by norm_num) (le_of_eq e6.symm)
    · simpa [blkB] using sum_nth_block_le 538 100 3907 (by norm_num) (le_of_eq e7.symm)
    · simpa [blkB] using sum_nth_block_le 638 100 4751 (by norm_num) (le_of_eq e8.symm)
    · simpa [blkB] using sum_nth_block_le 738 100 5639 (by norm_num) (le_of_eq e9.symm)
    · simpa [blkB] using sum_nth_block_le 838 100 6473 (by norm_num) (le_of_eq e10.symm)
  have hlast : ∑ i ∈ Finset.range 50, invnth (938 + i) ≤ (50 : ℚ) / 7411 :=
    sum_nth_block_le 938 50 7411 (by norm_num) (le_of_eq e11.symm)
  have hnumA : ∑ j ∈ Finset.range 6, (50 : ℚ) / blkA j
      = 50 / 809 + 50 / 1151 + 50 / 1511 + 50 / 1889 + 50 / 2287 + 50 / 2687 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, blkA]
    norm_num
  have hnumB : ∑ j ∈ Finset.range 5, (100 : ℚ) / blkB j
      = 100 / 3079 + 100 / 3907 + 100 / 4751 + 100 / 5639 + 100 / 6473 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, blkB]
    norm_num
  have hnum : (50 : ℚ) / 809 + 50 / 1151 + 50 / 1511 + 50 / 1889 + 50 / 2287 + 50 / 2687
      + 100 / 3079 + 100 / 3907 + 100 / 4751 + 100 / 5639 + 100 / 6473 + 50 / 7411
      < 2 - 1 / 1000 - 5 / 3 := by norm_num
  have h138 : ∑ i ∈ Finset.range 138, invnth i < 5 / 3 := by
    have h2 : ∑ i ∈ Finset.range 138,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
        = ∑ i ∈ Finset.range 138, invnth i :=
      Finset.sum_congr rfl (fun i _ => hconv i)
    rw [← h2]
    have h := sum_inv_odd_prime_range_138_lt
    have h0 : (0 : ℚ) < 4 / ((3 : ℚ) ^ 78) := by positivity
    linarith
  have houterA : ∑ j ∈ Finset.range 6, ∑ i ∈ Finset.range 50, invnth (138 + 50 * j + i)
      ≤ ∑ j ∈ Finset.range 6, (50 : ℚ) / blkA j :=
    Finset.sum_le_sum (fun j hj => hA j (Finset.mem_range.mp hj))
  have houterB : ∑ j ∈ Finset.range 5, ∑ i ∈ Finset.range 100, invnth (438 + 100 * j + i)
      ≤ ∑ j ∈ Finset.range 5, (100 : ℚ) / blkB j :=
    Finset.sum_le_sum (fun j hj => hB j (Finset.mem_range.mp hj))
  have t1 : ∑ i ∈ Finset.range 988, invnth i
      = ∑ i ∈ Finset.range 938, invnth i + ∑ i ∈ Finset.range 50, invnth (938 + i) := by
    have h := Finset.sum_range_add invnth 938 50
    have hj : (938 + 50 : ℕ) = 988 := by norm_num
    rw [hj] at h
    exact h
  have d1 := sum_range_split_blocks invnth 138 50 6
  have d2 := sum_range_split_blocks invnth 438 100 5
  have i1 : (138 + 50 * 6 : ℕ) = 438 := by norm_num
  have i2 : (438 + 100 * 5 : ℕ) = 938 := by norm_num
  rw [i1] at d1
  rw [i2] at d2
  rw [t1, d2, d1]
  linarith [h138, houterA, houterB, hlast, hnum, hnumA, hnumB]
-- simp.AI include end: sum_inv_odd_prime_range_988_lt

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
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

-- simp.AI include begin: not_deriv_two_mul_sub_four_card_le_fifteen sha256=1fd68c1e02a466194fce6d042a20ce81e58de16e287a3d43ad975f8e54123907
-- assembly

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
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

-- simp.AI include begin: sum_inv_odd_prime_card_le_fifteen sha256=03c8e6ed17d25a89fb284ba330608a42c1461295151003ac0403ab0d8e22e10a
-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
theorem sum_inv_odd_prime_card_le_fifteen (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card ≤ 15) :
    ∑ p ∈ T, (p : ℚ)⁻¹ < 6 / 5 := by
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hT' : ∀ p ∈ T, (Nat.Prime p ∧ p ≠ 2) := fun p hp => ⟨hT p hp, h2 p hp⟩
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos T.card T rfl hT'
  have h2le : ∑ i ∈ Finset.range T.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 15,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  have h3 : ∑ i ∈ Finset.range 15,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 6 / 5 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  linarith
-- simp.AI include end: sum_inv_odd_prime_card_le_fifteen
theorem not_deriv_two_mul_sub_four_card_le_fifteen (M : ℕ) (hsq : Squarefree M)
    (hodd : Odd M) (hcard2 : 2 ≤ M.primeFactors.card)
    (hcard15 : M.primeFactors.card ≤ 15) :
    (∑ p ∈ M.primeFactors, M / p) ≠ 2 * M - 4 := by
  intro h
  -- M is large: at least two distinct prime factors
  obtain ⟨p0, hp0, q0, hq0, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < M.primeFactors.card)
  have hp0p : Nat.Prime p0 := Nat.prime_of_mem_primeFactors hp0
  have hq0p : Nat.Prime q0 := Nat.prime_of_mem_primeFactors hq0
  have hp0d : p0 ∣ M := Nat.dvd_of_mem_primeFactors hp0
  have hq0d : q0 ∣ M := Nat.dvd_of_mem_primeFactors hq0
  have hcop : Nat.Coprime p0 q0 :=
    (Nat.coprime_primes hp0p hq0p).mpr hpq
  have hpqdvd : p0 * q0 ∣ M := hcop.mul_dvd_of_dvd_of_dvd hp0d hq0d
  have h3p : 3 ≤ p0 := by
    have h2 : p0 ≠ 2 := by
      intro h2; rw [h2] at hp0d
      obtain ⟨c, hc⟩ := hp0d
      obtain ⟨k, hk⟩ := hodd
      omega
    have := hp0p.two_le
    omega
  have h3q : 3 ≤ q0 := by
    have h2 : q0 ≠ 2 := by
      intro h2; rw [h2] at hq0d
      obtain ⟨c, hc⟩ := hq0d
      obtain ⟨k, hk⟩ := hodd
      omega
    have := hq0p.two_le
    omega
  have h9 : 9 ≤ p0 * q0 := Nat.mul_le_mul h3p h3q
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0, Nat.primeFactors_zero, Finset.card_empty] at hcard2
      omega
    · exact hpos
  have hM9 : 9 ≤ M := le_trans h9 (Nat.le_of_dvd hMpos hpqdvd)
  have hM2 : 2 ≤ M := by omega
  -- upper bound on the reciprocal sum
  have hodd2 : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hp2
    have hd : 2 ∣ M := by rw [← hp2]; exact Nat.dvd_of_mem_primeFactors hp
    obtain ⟨c, hc⟩ := hd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hupper : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 6 / 5 :=
    sum_inv_odd_prime_card_le_fifteen M.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) hodd2 hcard15
  -- exact value of the reciprocal sum
  have hS := inv_sum_eq_div M hM2 hsq
  have hval : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = 2 - 4 / (M : ℚ) := by
    rw [hS, h]
    have h4 : 4 ≤ 2 * M := by omega
    have hcast : ((2 * M - 4 : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
      rw [Nat.cast_sub h4]
      push_cast
      ring
    rw [hcast]
    have hMq : (M : ℚ) ≠ 0 := by
      have : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
      linarith
    field_simp
  have hM9q : (9 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM9
  have hlow : (6 : ℚ) / 5 < 2 - 4 / (M : ℚ) := by
    have hinv : (1 : ℚ) / (M : ℚ) ≤ (1 : ℚ) / 9 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 9) hM9q
    have hdiv : (4 : ℚ) / (M : ℚ) ≤ 4 / 9 := by
      rw [div_eq_mul_one_div (4 : ℚ) (M : ℚ), div_eq_mul_one_div (4 : ℚ) 9]
      linarith [hinv]
    linarith
  rw [hval] at hupper
  linarith
-- simp.AI include end: not_deriv_two_mul_sub_four_card_le_fifteen
theorem giuga_branch_card_ge_989 (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    989 ≤ M.primeFactors.card := by
  by_contra hlt
  push_neg at hlt
  have hT : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have h2ne : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hpe
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    rw [hpe] at hpdvd
    exact hodd.not_two_dvd_nat hpdvd
  have hcard988 : M.primeFactors.card ≤ 988 := by omega
  have hS : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 2 - 1 / 1000 :=
    lt_of_le_of_lt (sum_inv_odd_prime_envelope 988 M.primeFactors hT h2ne hcard988)
      sum_inv_odd_prime_range_988_lt
  have hinv := inv_sum_eq_div M hM hsq
  have hval : ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / (M : ℚ) < 2 - 1 / 1000 := by
    rw [← hinv]
    exact hS
  rw [h] at hval
  have hnum : ((2 * M - 4 : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
    have h4 : 4 ≤ 2 * M := by omega
    rw [Nat.cast_sub h4]
    push_cast
    ring
  rw [hnum] at hval
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have h0 : 0 < M := by omega
    exact_mod_cast h0
  rw [div_lt_iff₀ hMpos] at hval
  have hMltq : (M : ℚ) < 4000 := by linarith
  have hMlt : M < 4000 := by exact_mod_cast hMltq
  have h3le : ∀ p ∈ M.primeFactors, 3 ≤ p := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
    have hne : p ≠ 2 := h2ne p hp
    omega
  have hMge : 3 ^ M.primeFactors.card ≤ M := by
    calc 3 ^ M.primeFactors.card = ∏ _p ∈ M.primeFactors, 3 := by
          rw [Finset.prod_const]
      _ ≤ ∏ p ∈ M.primeFactors, p :=
          Finset.prod_le_prod (f := fun _p => 3) (g := fun p => p) (fun p hp => h3le p hp)
      _ = M := (prod_primeFactors_squarefree M hsq).symm
  have hcard15 : M.primeFactors.card ≤ 15 := by
    by_contra h4
    push_neg at h4
    have hpow : 3 ^ 16 ≤ 3 ^ M.primeFactors.card :=
      Nat.pow_le_pow_right (by norm_num) h4
    have h16 : (3 : ℕ) ^ 16 = 43046721 := by norm_num
    omega
  have hcard1 : 0 < M.primeFactors.card := by
    have hne : M.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    exact Finset.card_pos.mpr hne
  have hne1 : M.primeFactors.card ≠ 1 := by
    intro hc
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hpp : Nat.Prime p := by
      have hmem : p ∈ M.primeFactors := by rw [hp]; simp
      exact (Nat.mem_primeFactors.mp hmem).1
    have hMp : M = p := by
      have h1 := prod_primeFactors_squarefree M hsq
      rw [hp] at h1
      simpa using h1
    have hsum1 : ∑ q ∈ M.primeFactors, M / q = M / p := by
      rw [hp]
      simp
    rw [hsum1, hMp, Nat.div_self hpp.pos] at h
    omega
  have hcard2 : 2 ≤ M.primeFactors.card := by omega
  exact not_deriv_two_mul_sub_four_card_le_fifteen M hsq hodd hcard2 hcard15 h
-- simp.AI include end: giuga_branch_card_ge_989

-- simp.AI include begin: even_card_of_odd_deriv_two_mul_sub_four sha256=73d9b56b6120eb7fe060f582456579c10378a5b9a379891893905d1ac037a37c
-- assembly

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
theorem even_card_of_odd_deriv_two_mul_sub_four (M : ℕ) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : Even M.primeFactors.card := by
  have hD : ¬ Odd (∑ q ∈ M.primeFactors, M / q) := by
    rw [h]
    rintro ⟨k, hk⟩
    omega
  have hiff : Odd (∑ q ∈ M.primeFactors, M / q) ↔ Odd M.primeFactors.card :=
    odd_sum_div_odd_iff_card M hodd
  have hnot : ¬ Odd M.primeFactors.card := fun hc => hD (hiff.mpr hc)
  exact Nat.not_odd_iff_even.mp hnot
-- simp.AI include end: even_card_of_odd_deriv_two_mul_sub_four

theorem giuga_branch_card_ge_990 (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    990 ≤ M.primeFactors.card := by
  have h1 := giuga_branch_card_ge_989 M hsq hM hodd h
  obtain ⟨t, ht⟩ := even_card_of_odd_deriv_two_mul_sub_four M hodd h
  omega
-- simp.AI include end: giuga_branch_card_ge_990

theorem giuga_branch_card_gt_of_envelope (M K : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hK : M.primeFactors.card ≤ K)
    (hS : (∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) < 2 - 4 / 981075) :
    K < M.primeFactors.card := by
  exfalso
  set S : ℚ := ∑ i ∈ Finset.range K, ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ with hSdef
  have hlt2 : S < 2 := by
    have h1 : (2 : ℚ) - 4 / 981075 < 2 := by norm_num
    rw [hSdef]; linarith
  have henv := giuga_branch_rank_envelope M hM hsq hodd h K hK (by rw [← hSdef]; exact hlt2)
  have hcard := giuga_branch_card_ge_990 M hsq hM hodd h
  have hpos : (0 : ℚ) < 2 - S := by linarith
  have h4 : 4 / (2 - S) < 981075 := by
    rw [div_lt_iff₀ hpos]
    have h2 : (4 : ℚ) / 981075 < 2 - S := by linarith
    have hmul := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 981075)
    have h3 : (981075 : ℚ) * (4 / 981075) = 4 := by norm_num
    linarith
  have hquad : (990 : ℚ) * 991 ≤ (M.primeFactors.card : ℚ) * (M.primeFactors.card + 1) := by
    have hc : (990 : ℚ) ≤ (M.primeFactors.card : ℚ) := by exact_mod_cast hcard
    have hc1 : ((M.primeFactors.card : ℚ) + 1) = ((M.primeFactors.card + 1 : ℕ) : ℚ) := by
      push_cast; ring
    have hprod : (0 : ℚ) ≤ ((M.primeFactors.card : ℚ) - 990) * ((M.primeFactors.card : ℚ) + 991) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]
  have : (981090 : ℚ) = 990 * 991 := by norm_num
  linarith
-- simp.AI include end: giuga_branch_card_gt_of_envelope

-- simp.AI include begin: sum_inv_odd_prime_range_1411_lt sha256=ad15c52117ae64badcfb4a732eef8d401af048459c680fccee5d60531f54ee83
theorem giuga_branch_card_ge_1412 (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    1412 ≤ M.primeFactors.card := by
  by_contra hlt
  have hle : M.primeFactors.card ≤ 1411 := by omega
  have hgt : 1411 < M.primeFactors.card :=
    giuga_branch_card_gt_of_envelope M 1411 hM hsq hodd h hle
      sum_inv_odd_prime_range_1411_lt
  omega
-- simp.AI include end: giuga_branch_card_ge_1412

-- simp.AI include begin: prod_odd_primes_ge sha256=c50498142f144503036f24825e32f2027374e6274b8fe140bd5c067538a46829
-- simp.AI include begin: quarter_pow_le_product sha256=35eec978dabe493dc0dcad93b43b2b05761927580c357f3974b7c7ca445cdd7e
-- simp.AI include begin: three_mul_pow_le_four_pow_mul_product sha256=459b0bb390db6cd107d1a9d62df4de001ed4de99385a7ee409fed0a45eabac16
-- simp.AI include begin: pow_succ_le_three_mul_pow sha256=7a70472531f591ae2cd33a1525e9c8fc0df3fe33e713de500f37bc19f3f014f0
theorem pow_succ_le_three_mul_pow (k : ℕ) (hk : 1 ≤ k) : (k + 1) ^ k ≤ 3 * k ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hle : ((1 : ℝ) + 1 / k) ^ k ≤ Real.exp 1 :=
    Real.one_add_div_pow_le_exp (m := k) (x := 1) (by linarith)
  have h3 : ((1 : ℝ) + 1 / k) ^ k ≤ 3 := hle.trans (le_of_lt Real.exp_one_lt_three)
  have hdiv : ((1 : ℝ) + 1 / k) = ((k : ℝ) + 1) / k := by field_simp
  rw [hdiv] at h3
  rw [div_pow] at h3
  have hkpow : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have hreal : ((k : ℝ) + 1) ^ k ≤ 3 * (k : ℝ) ^ k := by
    rw [div_le_iff₀ hkpow] at h3
    linarith
  exact_mod_cast hreal
-- simp.AI include end: pow_succ_le_three_mul_pow

theorem three_mul_pow_le_four_pow_mul_product (k : ℕ) (hk : 14 ≤ k) :
    (3 * k) ^ k ≤ 4 ^ k * (3 ^ 5 * ∏ i ∈ Finset.range (k - 5), (3 * i + 11)) := by
  induction k, hk using Nat.le_induction with
  | base =>
      norm_num [Finset.prod_range_succ]
  | succ n hn ih =>
      have hpow := pow_succ_le_three_mul_pow n (by omega)
      have hn5 : n - 5 + 1 = (n + 1) - 5 := by omega
      have hprod : ∏ i ∈ Finset.range ((n + 1) - 5), (3 * i + 11)
          = (∏ i ∈ Finset.range (n - 5), (3 * i + 11)) * (3 * (n - 5) + 11) := by
        rw [← hn5, Finset.prod_range_succ]
      have hterm : 3 * (n - 5) + 11 = 3 * n - 4 := by omega
      rw [hprod, hterm]
      set P := ∏ i ∈ Finset.range (n - 5), (3 * i + 11)
      have hn4 : 9 * (n + 1) ≤ 4 * (3 * n - 4) := by omega
      calc (3 * (n + 1)) ^ (n + 1)
          = (3 * (n + 1)) * (3 * (n + 1)) ^ n := by
              rw [pow_succ]; ring
        _ = (3 * (n + 1)) * (3 ^ n * (n + 1) ^ n) := by
              rw [mul_pow]
        _ ≤ (3 * (n + 1)) * (3 ^ n * (3 * n ^ n)) := by
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
        _ = (9 * (n + 1)) * (3 * n) ^ n := by
              rw [mul_pow]; ring
        _ ≤ (4 * (3 * n - 4)) * (3 * n) ^ n := by
              exact Nat.mul_le_mul_right _ hn4
        _ ≤ (4 * (3 * n - 4)) * (4 ^ n * (3 ^ 5 * P)) := by
              exact Nat.mul_le_mul_left _ ih
        _ = 4 ^ (n + 1) * (3 ^ 5 * (P * (3 * n - 4))) := by
              rw [pow_succ]; ring
-- simp.AI include end: three_mul_pow_le_four_pow_mul_product

theorem quarter_pow_le_product (k : ℕ) (hk : 14 ≤ k) :
    (3 * k / 4) ^ k ≤ 3 ^ 5 * ∏ i ∈ Finset.range (k - 5), (3 * i + 11) := by
  have h := three_mul_pow_le_four_pow_mul_product k hk
  have hL : 4 * (3 * k / 4) ≤ 3 * k := by
    have := Nat.div_mul_le_self (3 * k) 4
    omega
  have hpowL : (4 * (3 * k / 4)) ^ k ≤ (3 * k) ^ k := Nat.pow_le_pow_left hL _
  rw [mul_pow] at hpowL
  have hle : 4 ^ k * (3 * k / 4) ^ k ≤ 4 ^ k * (3 ^ 5 * ∏ i ∈ Finset.range (k - 5), (3 * i + 11)) :=
    le_trans hpowL h
  exact Nat.le_of_mul_le_mul_left hle (by positivity)
-- simp.AI include end: quarter_pow_le_product

-- simp.AI include begin: odd_prime_prod_ge_P sha256=a224478e635f2a07c7da7189525d872ffa30f7180b87b87f7314e6eb3e7f52be
-- simp.AI include begin: odd_prime_finset_exists_large sha256=2d54848a8890eaa17b363b257e9e823a446508d9d7b71bd6b4e4e3797a61b95b
-- simp.AI include begin: primeCounting'_three_mul_sub_seven_le sha256=fb3d3ae458dfeecd58c9837b37693f922f1b3715d9bec852db8eb441227ac9ce
theorem primeCounting'_three_mul_sub_seven_le (j : ℕ) (hj : 6 ≤ j) :
    Nat.primeCounting' (3 * j - 7) ≤ j := by
  by_cases h6 : j = 6
  · rw [h6]; decide
  · have hj7 : 7 ≤ j := by omega
    have hbound : 5 + 2 * ((3 * j - 19) / 6 + 1) ≤ j := by omega
    have hrew : 3 * j - 7 = 12 + (3 * j - 19) := by omega
    rw [hrew]
    have h := Nat.primeCounting'_add_le (a := 6) (k := 12) (by norm_num) (by norm_num) (3 * j - 19)
    have h12 : Nat.primeCounting' 12 = 5 := by decide
    have htot : Nat.totient 6 = 2 := by decide
    rw [h12, htot] at h
    exact le_trans h hbound
-- simp.AI include end: primeCounting'_three_mul_sub_seven_le

theorem odd_prime_finset_exists_large (s : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q ∧ q ≠ 2) (hj : 6 ≤ s.card) :
    ∃ q ∈ s, 3 * s.card - 7 ≤ q := by
  by_contra hcon
  push Not at hcon
  have hsub : s ⊆ (Finset.range (3 * s.card - 7)).filter (fun q => Nat.Prime q ∧ q ≠ 2) := by
    intro q hq
    have h1 := hs q hq
    have h2 := hcon q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩
  have hcard := Finset.card_le_card hsub
  have hcard2 : ((Finset.range (3 * s.card - 7)).filter (fun q => Nat.Prime q ∧ q ≠ 2)).card
      = Nat.primeCounting' (3 * s.card - 7) - 1 := by
    have heq : (Finset.range (3 * s.card - 7)).filter (fun q => Nat.Prime q ∧ q ≠ 2)
        = (Nat.primesBelow (3 * s.card - 7)).erase 2 := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesBelow, Finset.mem_erase]
      tauto
    have h2 : 2 ∈ Nat.primesBelow (3 * s.card - 7) := by
      rw [Nat.mem_primesBelow]; exact ⟨by omega, Nat.prime_two⟩
    rw [heq, Finset.card_erase_of_mem h2, Nat.primesBelow_card_eq_primeCounting']
  have hpc : Nat.primeCounting' (3 * s.card - 7) ≤ s.card :=
    primeCounting'_three_mul_sub_seven_le s.card hj
  have hpos : 1 ≤ Nat.primeCounting' (3 * s.card - 7) := by
    have h2 : 2 ∈ Nat.primesBelow (3 * s.card - 7) := by
      rw [Nat.mem_primesBelow]; exact ⟨by omega, Nat.prime_two⟩
    have hc : 0 < (Nat.primesBelow (3 * s.card - 7)).card := Finset.card_pos.mpr ⟨2, h2⟩
    rwa [Nat.primesBelow_card_eq_primeCounting'] at hc
  omega
-- simp.AI include end: odd_prime_finset_exists_large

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

theorem odd_prime_prod_ge_P (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q ∧ q ≠ 2)
    (hk : 5 ≤ s.card) :
    3 ^ 5 * ∏ i ∈ Finset.range (s.card - 5), (3 * i + 11) ≤ ∏ q ∈ s, q := by
  have aux : ∀ k ≥ 5, ∀ t : Finset ℕ, t.card = k →
      (∀ q ∈ t, Nat.Prime q ∧ q ≠ 2) →
      3 ^ 5 * ∏ i ∈ Finset.range (k - 5), (3 * i + 11) ≤ ∏ q ∈ t, q := by
    intro k hk5
    induction k, hk5 using Nat.le_induction with
    | base =>
        intro t ht hts
        have ht5 : t.card = 5 := ht
        simp only [show (5 : ℕ) - 5 = 0 by norm_num, Finset.range_zero, Finset.prod_empty, mul_one]
        have hge : ∀ x ∈ t, 3 ≤ x := by
          intro x hx
          have hpx := (hts x hx).1
          have hne := (hts x hx).2
          have := hpx.two_le
          omega
        have hp := pow_card_le_prod_aux t 3 hge
        rw [ht5] at hp
        exact hp
    | succ n hn ih =>
        intro t ht hts
        have hcard : t.card = n + 1 := ht
        have hget := odd_prime_finset_exists_large t hts (by omega)
        obtain ⟨q, hq, hqge⟩ := hget
        rw [hcard] at hqge
        have hqge' : 3 * n - 4 ≤ q := by omega
        have hs' : ∀ x ∈ t.erase q, Nat.Prime x ∧ x ≠ 2 := by
          intro x hx
          exact hts x (Finset.mem_of_mem_erase hx)
        have hcard' : (t.erase q).card = n := by
          rw [Finset.card_erase_of_mem hq, hcard]; omega
        have ih' := ih (t.erase q) hcard' hs'
        have hprod : ∏ x ∈ t, x = q * ∏ x ∈ t.erase q, x := by
          rw [Finset.mul_prod_erase t (fun x => x) hq]
        have hrange : n + 1 - 5 = (n - 5) + 1 := by omega
        rw [hrange, Finset.prod_range_succ]
        have hterm : 3 * (n - 5) + 11 = 3 * n - 4 := by omega
        rw [hterm]
        set P := ∏ i ∈ Finset.range (n - 5), (3 * i + 11)
        have hstep1 : 3 ^ 5 * (P * (3 * n - 4)) = (3 ^ 5 * P) * (3 * n - 4) := by ring
        have hstep2 : (3 ^ 5 * P) * (3 * n - 4) ≤ (∏ x ∈ t.erase q, x) * (3 * n - 4) :=
          Nat.mul_le_mul_right _ ih'
        have hstep3 : (∏ x ∈ t.erase q, x) * (3 * n - 4) ≤ (∏ x ∈ t.erase q, x) * q :=
          Nat.mul_le_mul_left _ hqge'
        have hstep4 : (∏ x ∈ t.erase q, x) * q = ∏ x ∈ t, x := by
          rw [hprod, mul_comm]
        exact le_trans (le_trans (le_trans hstep1.le hstep2) hstep3) hstep4.le
  exact aux s.card hk s rfl hs
-- simp.AI include end: odd_prime_prod_ge_P

theorem prod_odd_primes_ge (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q ∧ q ≠ 2)
    (hk : 14 ≤ s.card) :
    (3 * s.card / 4) ^ s.card ≤ ∏ q ∈ s, q := by
  have h1 := odd_prime_prod_ge_P s hs (by omega)
  have h2 := quarter_pow_le_product s.card hk
  exact le_trans h2 h1
-- simp.AI include end: prod_odd_primes_ge

theorem giuga_card_upper_from_gap (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hp : Nat.Prime (M - 2)) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    3 * 5 ^ (M.primeFactors.card) ≤ M := by
  have hk : 1412 ≤ M.primeFactors.card := giuga_branch_card_ge_1412 M hsq hM hodd h
  have h2 : ¬ (2 ∣ M) := by
    obtain ⟨t, ht⟩ := hodd
    rintro ⟨s, hs⟩
    omega
  have hs : ∀ q ∈ M.primeFactors, Nat.Prime q ∧ q ≠ 2 := by
    intro q hq
    refine ⟨Nat.prime_of_mem_primeFactors hq, ?_⟩
    rintro rfl
    exact h2 (Nat.dvd_of_mem_primeFactors hq)
  have hge := prod_odd_primes_ge M.primeFactors hs (by omega : 14 ≤ M.primeFactors.card)
  have hMprod : M = ∏ q ∈ M.primeFactors, q := prod_primeFactors_squarefree M hsq
  have hstep1 : (3 * M.primeFactors.card / 4) ^ M.primeFactors.card ≤ M := by
    calc (3 * M.primeFactors.card / 4) ^ M.primeFactors.card ≤ ∏ q ∈ M.primeFactors, q := hge
      _ = M := hMprod.symm
  have hdiv : 6 ≤ 3 * M.primeFactors.card / 4 := by
    have h1 : 3 * 1412 / 4 ≤ 3 * M.primeFactors.card / 4 :=
      Nat.div_le_div_right (Nat.mul_le_mul_left 3 hk)
    norm_num at h1
    omega
  have hpow : ∀ n, 7 ≤ n → 3 * 5 ^ n ≤ 6 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      calc 3 * 5 ^ (m + 1) = 5 * (3 * 5 ^ m) := by ring
        _ ≤ 5 * 6 ^ m := Nat.mul_le_mul_left 5 ih
        _ ≤ 6 * 6 ^ m := Nat.mul_le_mul_right (6 ^ m) (by norm_num)
        _ = 6 ^ (m + 1) := by ring
  have hleft : 3 * 5 ^ (M.primeFactors.card) ≤ 6 ^ (M.primeFactors.card) := hpow _ (by omega)
  have h6le : 6 ^ (M.primeFactors.card) ≤ (3 * M.primeFactors.card / 4) ^ M.primeFactors.card :=
    Nat.pow_le_pow_left hdiv _
  exact le_trans (le_trans hleft h6le) hstep1
-- simp.AI include end: giuga_card_upper_from_gap

theorem giuga_branch_card1412_prime_le (M r : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hp : Nat.Prime (M - 2))
    (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4)
    (hcard : M.primeFactors.card = 1412) (hr : r ∈ M.primeFactors) :
    r ≤ 245268 := by
  have hq := giuga_branch_card1412_q_upper M r hM hodd hsq h hcard hr
  have hMlow := giuga_card_upper_from_gap M hM hodd hsq hp h
  have hMlow' : 3 * 5 ^ 1412 ≤ M := by
    have := hMlow
    rwa [hcard] at this
  by_contra hgt
  have hrge : (245269 : ℕ) ≤ r := by omega
  have hrgeQ : (245269 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hrge
  have h1 : (1 : ℚ) / (r : ℚ) ≤ 1 / 245269 := by
    exact one_div_le_one_div_of_le (by norm_num) hrgeQ
  have hq' : (4 : ℚ) / 981075 < (1 : ℚ) / (r : ℚ) + 4 / (M : ℚ) := by
    simpa [one_div] using hq
  have h3' : (4 : ℚ) / 981075 - 1 / 245269 < 4 / (M : ℚ) := by
    linarith [hq', h1]
  have hgap : (4 : ℚ) / 981075 - 1 / 245269 = 1 / ((981075 : ℚ) * 245269) := by norm_num
  have h3 : (1 : ℚ) / ((981075 : ℚ) * 245269) < 4 / (M : ℚ) := by
    rwa [hgap] at h3'
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hCq : (0 : ℚ) < (981075 : ℚ) * 245269 := by norm_num
  have hmul := mul_lt_mul_of_pos_right h3 hMpos
  have hR : (4 / (M : ℚ)) * (M : ℚ) = 4 := by field_simp
  have hL : ((1 : ℚ) / ((981075 : ℚ) * 245269)) * (M : ℚ) = (M : ℚ) / ((981075 : ℚ) * 245269) := by field_simp
  rw [hR, hL] at hmul
  have hmul2 := mul_lt_mul_of_pos_right hmul hCq
  have hL2 : ((M : ℚ) / ((981075 : ℚ) * 245269)) * ((981075 : ℚ) * 245269) = (M : ℚ) := by field_simp
  rw [hL2] at hmul2
  have hcast : (4 : ℚ) * ((981075 : ℚ) * 245269) = ((4 * (981075 * 245269) : ℕ) : ℚ) := by
    push_cast; ring
  have hMlt : (M : ℚ) < ((4 * (981075 * 245269) : ℕ) : ℚ) := by
    rw [← hcast]
    exact hmul2
  have hpow : (5 : ℕ) ^ 20 ≤ 5 ^ 1412 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hsmall : 4 * 981075 * 245269 < 5 ^ 20 := by norm_num
  have hle3 : (5 : ℕ) ^ 1412 ≤ 3 * 5 ^ 1412 := Nat.le_mul_of_pos_left (5 ^ 1412) (by norm_num : 0 < 3)
  have hbig : 4 * 981075 * 245269 < 3 * 5 ^ 1412 := lt_of_lt_of_le (lt_of_lt_of_le hsmall hpow) hle3
  have hMgt : (4 * 981075 * 245269 : ℕ) < M := lt_of_lt_of_le hbig hMlow'
  have hMgtQ : ((4 * (981075 * 245269) : ℕ) : ℚ) < (M : ℚ) := by exact_mod_cast hMgt
  linarith [hMlt, hMgtQ]
