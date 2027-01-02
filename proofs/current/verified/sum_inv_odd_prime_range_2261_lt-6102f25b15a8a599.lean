-- machinery header for the 2261-term odd-prime reciprocal bound

-- simp.AI include begin: filter_card_odd_primes_19998 sha256=fed000fb8cbf1578d172204b26b5639ac32c3cb02597066a7cf1f1d04c6c7bd3
set_option maxRecDepth 400000
set_option maxHeartbeats 30000000

def spList5 : List ℕ := (List.range 141).map (fun i => i + 2)

lemma spList5_bnd {p : ℕ} (hp : p ∈ spList5) : 2 ≤ p ∧ p ≤ 142 := by
  unfold spList5 at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  omega

lemma spList5_mem {p : ℕ} (h2 : 2 ≤ p) (h142 : p ≤ 142) : p ∈ spList5 := by
  unfold spList5
  rw [List.mem_map]
  exact ⟨p - 2, List.mem_range.mpr (by omega), by omega⟩

def smallOK5 (n : ℕ) : Bool :=
  decide (2 ≤ n) && spList5.all (fun p => decide (n % p ≠ 0 ∨ n = p))

lemma smallOK5_of_prime {n : ℕ} (hn : Nat.Prime n) : smallOK5 n = true := by
  unfold smallOK5
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  refine ⟨hn.two_le, ?_⟩
  intro p hp
  rw [decide_eq_true_iff]
  obtain ⟨hp2, hp142⟩ := spList5_bnd hp
  by_cases hpn : n = p
  · exact Or.inr hpn
  · left
    intro hmod
    have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases (Nat.dvd_prime hn).mp hdvd with h | h
    · omega
    · exact hpn h.symm

lemma prime_of_smallOK5 {n : ℕ} (hn : n ≤ 19999) (h : smallOK5 n = true) : Nat.Prime n := by
  rw [Nat.prime_def_lt]
  unfold smallOK5 at h
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  refine ⟨h2, ?_⟩
  have key : ∀ q : ℕ, 2 ≤ q → q ≤ 142 → q ∣ n → q ≠ n → False := by
    intro q hq2 hq142 hqdvd hqne
    have hcond := hall q (spList5_mem hq2 hq142)
    rw [decide_eq_true_iff] at hcond
    rcases hcond with hmod | heq
    · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hqdvd)
    · exact hqne heq.symm
  intro m hmlt hmdvd
  by_contra hm1
  have hm2 : 2 ≤ m := by
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0] at hmdvd
      have hzero : n = 0 := Nat.eq_zero_of_zero_dvd hmdvd
      omega
    omega
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 from hm1)
  have hpdm : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
  have pdvd : p ∣ n := dvd_trans hpdvd hmdvd
  have plt : p < n := lt_of_le_of_lt hpdm hmlt
  have hp2 : 2 ≤ p := hpprime.two_le
  by_cases hp142 : p ≤ 142
  · exact key p hp2 hp142 pdvd (by omega)
  · have hp143 : 143 ≤ p := by omega
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' pdvd
    have hdiv2 : 2 ≤ n / p := by
      have hpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) pdvd) hpprime.pos
      by_contra hlt
      have h1 : n / p = 1 := by omega
      rw [h1, mul_one] at hmul
      omega
    have hdiv142 : n / p ≤ 142 := by
      have hle : 143 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right (n / p) hp143
      rw [hmul] at hle
      omega
    obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd (show n / p ≠ 1 by omega)
    have hq2 : 2 ≤ q := hqprime.two_le
    have hqle : q ≤ n / p := Nat.le_of_dvd (by omega) hqdvd
    have hq142 : q ≤ 142 := le_trans hqle hdiv142
    have hqdn : q ∣ n := by
      obtain ⟨k, hk⟩ := hqdvd
      exact ⟨p * k, by rw [← hmul, hk]; ring⟩
    have hqne : q ≠ n := by
      have hlt : n / p < n := Nat.div_lt_self (by omega) hpprime.one_lt
      omega
    exact key q hq2 hq142 hqdn hqne

def rfast5 (n : ℕ) : Prop :=
  (n ≤ 19999 ∧ smallOK5 n = true ∧ n ≠ 2) ∨ (19999 < n ∧ Nat.Prime n ∧ n ≠ 2)

instance rfast5Decidable (n : ℕ) : Decidable (rfast5 n) := by
  unfold rfast5
  infer_instance

lemma rfast5_iff (n : ℕ) : rfast5 n ↔ Nat.Prime n ∧ n ≠ 2 := by
  unfold rfast5
  by_cases hn : n ≤ 19999
  · constructor
    · rintro (⟨_, h, hne⟩ | ⟨hgt, _, _⟩)
      · exact ⟨prime_of_smallOK5 hn h, hne⟩
      · omega
    · rintro ⟨hp, hne⟩
      exact Or.inl ⟨hn, smallOK5_of_prime hp, hne⟩
  · constructor
    · rintro (⟨hle, _, _⟩ | ⟨_, hp, hne⟩)
      · omega
      · exact ⟨hp, hne⟩
    · rintro ⟨hp, hne⟩
      exact Or.inr ⟨by omega, hp, hne⟩

lemma goal_pred_inf5 : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  rw [hset]
  exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)

lemma rfast5_inf : (Set.ofPred rfast5).Infinite := by
  have hset : Set.ofPred rfast5 = Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) := by
    ext n
    simp only [Set.mem_ofPred_eq]
    exact rfast5_iff n
  rw [hset]
  exact goal_pred_inf5

lemma count_eq_fast5 (a : ℕ) :
    Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) a = Nat.count rfast5 a := by
  induction a with
  | zero => rfl
  | succ n ih =>
      rw [Nat.count_succ, Nat.count_succ, ih]
      by_cases h : rfast5 n
      · rw [if_pos h, if_pos ((rfast5_iff n).mp h)]
      · rw [if_neg h, if_neg (fun hh => h ((rfast5_iff n).mpr hh))]

lemma nth_eq_fast5 (k : ℕ) :
    Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) k = Nat.nth rfast5 k := by
  apply le_antisymm
  · have h1 : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)
        (Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) k) ≤ k :=
      (Nat.count_le_iff_le_nth goal_pred_inf5).mpr le_rfl
    rw [count_eq_fast5] at h1
    exact (Nat.count_le_iff_le_nth rfast5_inf).mp h1
  · have h1 : Nat.count rfast5 (Nat.nth rfast5 k) ≤ k :=
      (Nat.count_le_iff_le_nth rfast5_inf).mpr le_rfl
    rw [← count_eq_fast5] at h1
    exact (Nat.count_le_iff_le_nth goal_pred_inf5).mp h1

lemma sum_nth_eq_sum_filter5 (r : ℕ → Prop) [DecidablePred r] (f : ℕ → ℚ) (N : ℕ) :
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

def pinS5 : Finset ℕ := (Finset.range 19999).filter rfast5

theorem pinS5_eq : pinS5 = (Finset.range 19999).filter (fun q => Nat.Prime q ∧ q ≠ 2) := by
  unfold pinS5
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hq, hr⟩
    exact ⟨hq, (rfast5_iff q).mp hr⟩
  · rintro ⟨hq, hp⟩
    exact ⟨hq, (rfast5_iff q).mpr hp⟩

theorem filter_card_odd_primes_19998 :
    ((Finset.range 19999).filter (fun q => Nat.Prime q ∧ q ≠ 2)).card = 2261 := by
  rw [← pinS5_eq]
  decide
-- simp.AI include end: filter_card_odd_primes_19998
def Tnat5 : ℕ :=
  ∑ x ∈ Finset.range 19999, if rfast5 x then (10^16 / x) else 0

theorem Tnat5_cert : (Tnat5 + 2261) * 19999000 < 10^16 * 41097501 := by
  unfold Tnat5
  decide

theorem sum_inv_odd_prime_range_2261_lt :
    ∑ i ∈ Finset.range 2261,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 41097501 / 19999000 := by
  have hconv : ∀ i : ℕ,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
        = ((Nat.nth rfast5 i : ℕ) : ℚ)⁻¹ := by
    intro i
    rw [nth_eq_fast5 i]
  have hsum : ∑ i ∈ Finset.range 2261,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      = ∑ i ∈ Finset.range 2261, ((Nat.nth rfast5 i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_congr rfl (fun i _ => hconv i)
  rw [hsum]
  have hc : Nat.count rfast5 19999 = 2261 := by decide
  rw [← hc]
  rw [sum_nth_eq_sum_filter5 rfast5 (fun x : ℕ => ((x : ℕ) : ℚ)⁻¹) 19999]
  have hterm : ∀ x ∈ Finset.range 19999,
      (if rfast5 x then ((x : ℕ) : ℚ)⁻¹ else 0)
        ≤ (if rfast5 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ) := by
    intro x hx
    by_cases h : rfast5 x
    · rw [if_pos h, if_pos h]
      obtain ⟨hpx, hxne⟩ := (rfast5_iff x).mp h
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
  have h1 : ∑ x ∈ Finset.range 19999, (if rfast5 x then ((x : ℕ) : ℚ)⁻¹ else 0)
      ≤ ∑ x ∈ Finset.range 19999,
          (if rfast5 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ) :=
    Finset.sum_le_sum hterm
  have h2 : ∑ x ∈ Finset.range 19999,
        (if rfast5 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0) / (10^16 : ℚ)
      = (∑ x ∈ Finset.range 19999,
          (if rfast5 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)) / (10^16 : ℚ) := by
    rw [Finset.sum_div]
  have h3 : ∑ x ∈ Finset.range 19999,
      (if rfast5 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)
      = (Tnat5 : ℚ) + 2261 := by
    have hsplit : ∑ x ∈ Finset.range 19999,
        (if rfast5 x then (((10^16 / x : ℕ) : ℚ) + 1) else 0)
        = (∑ x ∈ Finset.range 19999, (if rfast5 x then ((10^16 / x : ℕ) : ℚ) else 0))
          + ∑ x ∈ Finset.range 19999, (if rfast5 x then (1 : ℚ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : rfast5 x <;> simp [h]
    rw [hsplit]
    have hA : ∑ x ∈ Finset.range 19999, (if rfast5 x then ((10^16 / x : ℕ) : ℚ) else 0)
        = (Tnat5 : ℚ) := by
      rw [Tnat5, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : rfast5 x <;> simp [h]
    have hB : ∑ x ∈ Finset.range 19999, (if rfast5 x then (1 : ℚ) else 0) = 2261 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.filter rfast5 (Finset.range 19999)).card = 2261 := by
        rw [← Nat.count_eq_card_filter_range (p := rfast5) (n := 19999), hc]
      exact_mod_cast hcard
    rw [hA, hB]
  rw [h2, h3] at h1
  have hcertQ : (((Tnat5 : ℚ) + 2261) * 19999000) < ((10^16 : ℚ) * 41097501) := by
    exact_mod_cast Tnat5_cert
  have hfinal : ((Tnat5 : ℚ) + 2261) / (10^16 : ℚ) < 41097501 / 19999000 := by
    have hD : (0 : ℚ) < (10^16 : ℚ) := by norm_num
    rw [div_lt_iff₀ hD]
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℚ) < 19999000)]
    nlinarith [hcertQ]
  exact lt_of_le_of_lt h1 hfinal
