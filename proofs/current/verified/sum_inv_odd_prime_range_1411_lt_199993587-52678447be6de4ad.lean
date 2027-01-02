import Mathlib

-- sum_inv_odd_prime_range_1411_lt_199993587

-- simp.AI include begin: sum_inv_odd_prime_range_1411_lt_strong sha256=4378253bebc69aff1ff7fc1705906573d98647a06ec939859239d3fc31c6d242
-- sum_inv_odd_prime_range_1411_lt_strong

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

theorem Tnat2_tight_cert : (Tnat2 + 1411) * 100000 < 10^16 * 199994 := by
  unfold Tnat2
  decide

theorem sum_inv_odd_prime_range_1411_lt_strong :
    ∑ i ∈ Finset.range 1411,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 199994 / 100000 := by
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
  have hcertQ : (((Tnat2 : ℚ) + 1411) * 100000) < ((10^16 : ℚ) * 199994) := by
    exact_mod_cast Tnat2_tight_cert
  have hfinal : ((Tnat2 : ℚ) + 1411) / (10^16 : ℚ) < 199994 / 100000 := by
    have hD : (0 : ℚ) < (10^16 : ℚ) := by norm_num
    have hE : (0 : ℚ) < (100000 : ℚ) := by norm_num
    rw [div_lt_div_iff₀ hD hE]
    nlinarith [hcertQ]
  exact lt_of_le_of_lt h1 hfinal
-- simp.AI include end: sum_inv_odd_prime_range_1411_lt_strong

theorem Tnat2_sharp_cert : Tnat2 + 1411 < 199993587 * 100000000 := by
  unfold Tnat2
  decide

theorem sum_inv_odd_prime_range_1411_lt_199993587 :
    ∑ i ∈ Finset.range 1411,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 199993587 / 100000000 := by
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
  have hcertQ : ((Tnat2 : ℚ) + 1411) < ((199993587 : ℚ) * 100000000) := by
    exact_mod_cast Tnat2_sharp_cert
  have hfinal : ((Tnat2 : ℚ) + 1411) / (10^16 : ℚ)
      < 199993587 / 100000000 := by
    have hD : (0 : ℚ) < (10^16 : ℚ) := by norm_num
    rw [div_lt_iff₀ hD]
    calc ((Tnat2 : ℚ) + 1411)
        < (199993587 : ℚ) * 100000000 := hcertQ
      _ = (199993587 / 100000000 : ℚ) * (10^16 : ℚ) := by
        norm_num
  exact lt_of_le_of_lt h1 hfinal
