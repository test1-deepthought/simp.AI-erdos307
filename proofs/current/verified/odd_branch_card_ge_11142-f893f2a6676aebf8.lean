import Mathlib

-- simp.AI include begin: odd_branch_card_ge_5952 sha256=3afe0b67cc65e4b5ce5968bf72b4f1245458a19e6799f0c569c598fd8a7e1f4a
-- simp.AI include begin: nth_ge_of_filter_card_le sha256=4a1e04b8fcf92d4c50114ee6985636fbdc3230e630a91b8039316114a1ab7f06
theorem nth_ge_of_filter_card_le (f : ℕ → Prop) [DecidablePred f]
    (hinf : (Set.ofPred f).Infinite) (B i : ℕ)
    (hcard : ((Finset.range (B + 1)).filter f).card ≤ i) :
    B < Nat.nth f i := by
  by_contra hcon
  have hle : Nat.nth f i ≤ B := by omega
  have hsub : (Finset.range (i + 1)).image (fun j => Nat.nth f j)
      ⊆ (Finset.range (B + 1)).filter f := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjle : j ≤ i := by
      have := Finset.mem_range.mp hj
      omega
    have hmono : Nat.nth f j ≤ Nat.nth f i := Nat.nth_monotone hinf hjle
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Nat.nth_mem_of_infinite hinf j⟩
  have hinj : Function.Injective (fun j : ℕ => Nat.nth f j) :=
    (Nat.nth_strictMono hinf).injective
  have hc : ((Finset.range (i + 1)).image (fun j => Nat.nth f j)).card = i + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hle2 := Finset.card_le_card hsub
  omega
-- simp.AI include end: nth_ge_of_filter_card_le

-- simp.AI include begin: odd_branch_card_ge_1412 sha256=6619f6248be74e1394c8339c0869ff736a18ef7756dd5d44606b27705d47f2c5
-- simp.AI include begin: odd_branch_recip_gt_q1_sub_one sha256=59deae37651690ef3f5957575ed87f3cb13104ccc470b913a3a6d83badfe55fb
-- simp.AI include begin: odd_branch_D_linear_identity sha256=ad26d248688a8ef3c624ed5fc4d3f31e3e2ac6b43d29680b51763f286fe99f07
theorem odd_branch_D_linear_identity (m q1 q2 : ℕ)
    (hsum : q1 + q2 = 2 * m)
    (hprod : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) :
    2 * (∑ r ∈ m.primeFactors, m / r) + m + q1 ^ 2 = 2 * m * q1 := by
  set D := ∑ r ∈ m.primeFactors, m / r with hD
  have hsum' : (q1 : ℤ) + (q2 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hsum
  have hprod' : (q1 : ℤ) * (q2 : ℤ) = (m : ℤ) + 2 * (D : ℤ) := by exact_mod_cast hprod
  have hq2Z : (q2 : ℤ) = 2 * (m : ℤ) - (q1 : ℤ) := by omega
  have key : (q1 : ℤ) * (2 * (m : ℤ) - (q1 : ℤ)) = (m : ℤ) + 2 * (D : ℤ) := by
    rw [← hq2Z]; exact hprod'
  have hcast : ((2 * D + m + q1 ^ 2 : ℕ) : ℤ) = ((2 * m * q1 : ℕ) : ℤ) := by
    push_cast
    nlinarith [key]
  exact_mod_cast hcast
-- simp.AI include end: odd_branch_D_linear_identity

theorem odd_branch_recip_gt_q1_sub_one (m q1 q2 : ℕ) (hq1 : 1 ≤ q1)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1m : q1 * q1 < m) :
    m * (q1 - 1) < ∑ r ∈ m.primeFactors, m / r := by
  have hid := odd_branch_D_linear_identity m q1 q2 hMfac hsplit
  set D := ∑ r ∈ m.primeFactors, m / r with hDs
  have h1 : (2 : ℤ) * (D : ℤ) + (m : ℤ) + (q1 : ℤ) ^ 2 = 2 * (m : ℤ) * (q1 : ℤ) := by
    exact_mod_cast hid
  have hq1sq : q1 ^ 2 < m := by simpa [pow_two] using hq1m
  have h2 : (q1 : ℤ) ^ 2 < (m : ℤ) := by exact_mod_cast hq1sq
  have hsub : ((q1 - 1 : ℕ) : ℤ) = (q1 : ℤ) - 1 := by
    simpa using Nat.cast_sub (R := ℤ) hq1
  have key : (m : ℤ) * ((q1 : ℤ) - 1) < (D : ℤ) := by nlinarith [h1, h2]
  have key' : ((m * (q1 - 1) : ℕ) : ℤ) < (D : ℤ) := by
    have hcast : ((m * (q1 - 1) : ℕ) : ℤ) = (m : ℤ) * ((q1 : ℤ) - 1) := by
      push_cast [hsub]
      ring
    rw [hcast]
    exact key
  exact_mod_cast key'
-- simp.AI include end: odd_branch_recip_gt_q1_sub_one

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

-- simp.AI include begin: sum_inv_odd_prime_envelope sha256=146023e02d2c68d4ef2674de6fbc8069f050ca53dc3f20767ddd475ea4bee525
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

theorem odd_branch_card_ge_1412 (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hoddm : Odd m)
    (hq1 : Nat.Prime q1) (hodd1 : Odd q1) (hq2 : Nat.Prime q2) (hodd2 : Odd q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1m : q1 * q1 < m) :
    1412 ≤ m.primeFactors.card := by
  set D := ∑ r ∈ m.primeFactors, m / r with hDs
  have hq1ge3 : 3 ≤ q1 := by
    have h2 : 2 ≤ q1 := hq1.two_le
    have hq1odd : q1 % 2 = 1 := by
      obtain ⟨k, hk⟩ := hodd1
      omega
    omega
  have hD : m * (q1 - 1) < D := by
    simpa [hDs] using odd_branch_recip_gt_q1_sub_one m q1 q2 (by omega : 1 ≤ q1) hMfac hsplit hq1m
  have hD2 : 2 * m < D := by
    have hq1m1 : 2 ≤ q1 - 1 := by omega
    have h1 : m * 2 ≤ m * (q1 - 1) := Nat.mul_le_mul_left m hq1m1
    omega
  have hm0 : (0 : ℚ) < (m : ℚ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hSdiv : ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ = (D : ℚ) / (m : ℚ) := by
    have h := inv_sum_eq_div m hm hsqm
    rw [← hDs] at h
    exact h
  have hS : (2 : ℚ) < ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ := by
    rw [hSdiv, lt_div_iff₀ hm0]
    have h2 : (2 : ℚ) * (m : ℚ) < (D : ℚ) := by exact_mod_cast hD2
    simpa using h2
  have hprime : ∀ p ∈ m.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hne2 : ∀ p ∈ m.primeFactors, p ≠ 2 := by
    intro p hp hpe
    rw [hpe] at hp
    have hdvd : 2 ∣ m := (Nat.mem_primeFactors.mp hp).2.1
    obtain ⟨k, hk⟩ := hdvd
    obtain ⟨j, hj⟩ := hoddm
    omega
  by_contra hcon
  have hle : m.primeFactors.card ≤ 1411 := by omega
  have henv := sum_inv_odd_prime_envelope 1411 m.primeFactors hprime hne2 hle
  have hlt := sum_inv_odd_prime_range_1411_lt
  linarith [hS, henv, hlt]
-- simp.AI include end: odd_branch_card_ge_1412

-- simp.AI include begin: odd_branch_recip_gt_q1_sub_one sha256=59deae37651690ef3f5957575ed87f3cb13104ccc470b913a3a6d83badfe55fb
-- simp.AI include begin: odd_branch_D_linear_identity sha256=ad26d248688a8ef3c624ed5fc4d3f31e3e2ac6b43d29680b51763f286fe99f07
-- simp.AI include end: odd_branch_recip_gt_q1_sub_one

-- simp.AI include begin: odd_branch_u_exact sha256=50fb8d69c8de3ea69725e0891820290021d1d821821d962a43cb52810a1ea0c7
-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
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

-- simp.AI include begin: sum_inv_odd_prime_envelope sha256=146023e02d2c68d4ef2674de6fbc8069f050ca53dc3f20767ddd475ea4bee525
-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
-- simp.AI include end: sum_inv_odd_prime_envelope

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

-- simp.AI include begin: filter_card_odd_primes_9100 sha256=3af6128997985d24905bf5f44bd84970031b170abec88a9f46e98c7c4cfa26cb
theorem smallOK2_of_prime2 {n : ℕ} (hn : Nat.Prime n) : smallOK2 n = true := by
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

theorem prime_of_smallOK2_2 {n : ℕ} (hn : n ≤ 11789) (h : smallOK2 n = true) : Nat.Prime n := by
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

theorem rfast2_iff2 (n : ℕ) : rfast2 n ↔ Nat.Prime n ∧ n ≠ 2 := by
  unfold rfast2
  by_cases hn : n ≤ 11789
  · constructor
    · rintro (⟨_, h, hne⟩ | ⟨hgt, _, _⟩)
      · exact ⟨prime_of_smallOK2_2 hn h, hne⟩
      · omega
    · rintro ⟨hp, hne⟩
      exact Or.inl ⟨hn, smallOK2_of_prime2 hp, hne⟩
  · constructor
    · rintro (⟨hle, _, _⟩ | ⟨_, hp, hne⟩)
      · omega
      · exact ⟨hp, hne⟩
    · rintro ⟨hp, hne⟩
      exact Or.inr ⟨by omega, hp, hne⟩

def pinS2 : Finset ℕ := (Finset.range 9101).filter rfast2

theorem pinS2_eq : pinS2 = (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) := by
  unfold pinS2
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hq, hr⟩
    exact ⟨hq, (rfast2_iff2 q).mp hr⟩
  · rintro ⟨hq, hp⟩
    exact ⟨hq, (rfast2_iff2 q).mpr hp⟩

theorem filter_card_odd_primes_9100 : ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).card = 1127 := by
  rw [← pinS2_eq]
  decide
-- simp.AI include end: filter_card_odd_primes_9100

theorem odd_branch_card_ge_5952 (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hoddm : Odd m)
    (hq1 : Nat.Prime q1) (hodd1 : Odd q1) (hq2 : Nat.Prime q2) (hodd2 : Odd q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1m : q1 * q1 < m) :
    5952 ≤ m.primeFactors.card := by
  set D := ∑ r ∈ m.primeFactors, m / r with hDs
  have hprime : ∀ p ∈ m.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hne2 : ∀ p ∈ m.primeFactors, p ≠ 2 := by
    intro p hp hpe
    rw [hpe] at hp
    have hdvd : 2 ∣ m := (Nat.mem_primeFactors.mp hp).2.1
    obtain ⟨k, hk⟩ := hdvd
    obtain ⟨j, hj⟩ := hoddm
    omega
  have hm0 : (0 : ℚ) < (m : ℚ) := by
    have hpos : 0 < m := by omega
    exact_mod_cast hpos
  have hSdiv : ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ = (D : ℚ) / (m : ℚ) := by
    have h := inv_sum_eq_div m hm hsqm
    rw [← hDs] at h
    exact h
  have hq1ge1 : 1 ≤ q1 := hq1.one_le
  have hD : m * (q1 - 1) < D := by
    simpa [hDs] using odd_branch_recip_gt_q1_sub_one m q1 q2 hq1ge1 hMfac hsplit hq1m
  have hlow : ((q1 : ℚ) - 1) < (D : ℚ) / (m : ℚ) := by
    rw [lt_div_iff₀ hm0]
    have h1 : ((m * (q1 - 1) : ℕ) : ℚ) < (D : ℚ) := by exact_mod_cast hD
    have h2 : ((m * (q1 - 1) : ℕ) : ℚ) = (m : ℚ) * ((q1 : ℚ) - 1) := by
      push_cast
      rw [Nat.cast_sub hq1ge1]
      ring
    rw [h2] at h1
    linarith [h1]
  have hlowS : ((q1 : ℚ) - 1) < ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ := by
    rw [hSdiv]
    exact hlow
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have hcardge := odd_branch_card_ge_1412 m q1 q2 hm hsqm hoddm hq1 hodd1 hq2 hodd2
    hMfac hsplit hq1m
  by_contra hcon
  have hcardle : m.primeFactors.card ≤ 5951 := by omega
  have henv := sum_inv_odd_prime_envelope m.primeFactors.card m.primeFactors hprime hne2 (le_refl _)
  have hk : 1411 + (m.primeFactors.card - 1411) = m.primeFactors.card := by omega
  have hsplit' := Finset.sum_range_add
    (fun i => ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) 1411
    (m.primeFactors.card - 1411)
  rw [hk] at hsplit'
  have hfilt : ((Finset.range (9100 + 1)).filter (fun q => Nat.Prime q ∧ q ≠ 2)).card ≤ 1411 := by
    have h : ((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).card = 1127 :=
      filter_card_odd_primes_9100
    rw [show (9100 : ℕ) + 1 = 9101 from rfl, h]
    norm_num
  have hnth : (9100 : ℕ) < (Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1411 : ℕ) :=
    nth_ge_of_filter_card_le (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf 9100 1411 hfilt
  have hterm : ∀ j ∈ Finset.range (m.primeFactors.card - 1411),
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (1411 + j) : ℕ) : ℚ)⁻¹
        ≤ (1 : ℚ) / 9101 := by
    intro j hj
    have hmono : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1411
        ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (1411 + j) :=
      Nat.nth_monotone hinf (by omega)
    have h9101 : (9101 : ℕ) ≤ (Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (1411 + j) : ℕ) := by
      omega
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h9101)
  have hsum :
      ∑ j ∈ Finset.range (m.primeFactors.card - 1411),
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (1411 + j) : ℕ) : ℚ)⁻¹
        ≤ ((m.primeFactors.card - 1411 : ℕ) : ℚ) * (1 / 9101) := by
    calc ∑ j ∈ Finset.range (m.primeFactors.card - 1411),
            ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (1411 + j) : ℕ) : ℚ)⁻¹
          ≤ ∑ _j ∈ Finset.range (m.primeFactors.card - 1411), ((1 : ℚ) / 9101) :=
            Finset.sum_le_sum hterm
      _ = ((m.primeFactors.card - 1411 : ℕ) : ℚ) * (1 / 9101) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hnum : (m.primeFactors.card - 1411 : ℕ) ≤ 4540 := by omega
  have hnumq : ((m.primeFactors.card - 1411 : ℕ) : ℚ) * (1 / 9101) ≤ 4540 / 9101 := by
    have h1 : ((m.primeFactors.card - 1411 : ℕ) : ℚ) ≤ 4540 := by exact_mod_cast hnum
    have := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℚ) ≤ 1 / 9101)
    linarith [this]
  have h1411 := sum_inv_odd_prime_range_1411_lt
  have hupper : ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ ≤ 2 - 4 / 981075 + 4540 / 9101 := by
    linarith [henv, hsplit', hsum, hnumq, h1411]
  have hq1lt4 : q1 < 4 := by
    have hq : ((q1 : ℚ) - 1) < 2 - 4 / 981075 + 4540 / 9101 := lt_of_lt_of_le hlowS hupper
    have hnum3 : (2 : ℚ) - 4 / 981075 + 4540 / 9101 < 3 := by norm_num
    have h1 : (q1 : ℚ) < 4 := by linarith
    exact_mod_cast h1
  have hq1ge3 : 3 ≤ q1 := by
    have h2le : 2 ≤ q1 := hq1.two_le
    have hq1odd : q1 % 2 = 1 := by
      obtain ⟨k, hk⟩ := hodd1
      omega
    omega
  have hq1eq3 : q1 = 3 := by omega
  have hu := odd_branch_u_exact m q1 q2 hm hsqm hMfac hsplit
  have hSnear : ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ = (5 : ℚ) / 2 - 9 / (2 * (m : ℚ)) := by
    rw [hq1eq3] at hu
    rw [hu]
    norm_num
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsqm
  have hpow : 2 ^ m.primeFactors.card ≤ m := by
    calc (2 : ℕ) ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by
          rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ = m := hprod
  have hm_big : 8192 ≤ m := by
    have h1 : (2 : ℕ) ^ 1412 ≤ m :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hcardge) hpow
    have h2 : (2 : ℕ) ^ 13 ≤ (2 : ℕ) ^ 1412 :=
      Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have h3 : (2 : ℕ) ^ 13 = 8192 := by norm_num
    omega
  have hsmall : (9 : ℚ) / (2 * (m : ℚ)) ≤ 1 / 1000 := by
    have hmq : ((8192 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_big
    have hden : (2 : ℚ) * ((8192 : ℕ) : ℚ) ≤ 2 * (m : ℚ) := by linarith
    have hposd : (0 : ℚ) < 2 * ((8192 : ℕ) : ℚ) := by norm_num
    calc (9 : ℚ) / (2 * (m : ℚ)) ≤ 9 / (2 * ((8192 : ℕ) : ℚ)) :=
          div_le_div_of_nonneg_left (by norm_num) hposd hden
      _ ≤ 1 / 1000 := by norm_num
  have hgap : (2 : ℚ) - 4 / 981075 + 4540 / 9101 < (5 : ℚ) / 2 - 1 / 1000 := by norm_num
  linarith [hupper, hSnear, hsmall, hgap]
-- simp.AI include end: odd_branch_card_ge_5952

-- simp.AI include begin: filter_card_odd_primes_19998 sha256=fed000fb8cbf1578d172204b26b5639ac32c3cb02597066a7cf1f1d04c6c7bd3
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

-- simp.AI include begin: sum_inv_odd_prime_range_2261_lt sha256=6102f25b15a8a5997b4ba529fa11de5ef6bdeaef32fedd552bf3124860cb94c8
-- machinery header for the 2261-term odd-prime reciprocal bound

-- simp.AI include begin: filter_card_odd_primes_19998 sha256=fed000fb8cbf1578d172204b26b5639ac32c3cb02597066a7cf1f1d04c6c7bd3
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
-- simp.AI include end: sum_inv_odd_prime_range_2261_lt

theorem odd_branch_card_ge_11142 (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m)
    (hoddm : Odd m)
    (hq1 : Nat.Prime q1) (hodd1 : Odd q1) (hq2 : Nat.Prime q2) (hodd2 : Odd q2)
    (hMfac : q1 + q2 = 2 * m)
    (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r))
    (hq1m : q1 * q1 < m) :
    11142 ≤ m.primeFactors.card := by
  set D := ∑ r ∈ m.primeFactors, m / r with hDs
  have hprime : ∀ p ∈ m.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hne2 : ∀ p ∈ m.primeFactors, p ≠ 2 := by
    intro p hp hpe
    rw [hpe] at hp
    have hdvd : 2 ∣ m := (Nat.mem_primeFactors.mp hp).2.1
    obtain ⟨k, hk⟩ := hdvd
    obtain ⟨j, hj⟩ := hoddm
    omega
  have hm0 : (0 : ℚ) < (m : ℚ) := by
    have hpos : 0 < m := by omega
    exact_mod_cast hpos
  have hSdiv : ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ = (D : ℚ) / (m : ℚ) := by
    have h := inv_sum_eq_div m hm hsqm
    rw [← hDs] at h
    exact h
  have hq1ge1 : 1 ≤ q1 := hq1.one_le
  have hD : m * (q1 - 1) < D := by
    simpa [hDs] using odd_branch_recip_gt_q1_sub_one m q1 q2 hq1ge1 hMfac hsplit hq1m
  have hlow : ((q1 : ℚ) - 1) < (D : ℚ) / (m : ℚ) := by
    rw [lt_div_iff₀ hm0]
    have h1 : ((m * (q1 - 1) : ℕ) : ℚ) < (D : ℚ) := by exact_mod_cast hD
    have h2 : ((m * (q1 - 1) : ℕ) : ℚ) = (m : ℚ) * ((q1 : ℚ) - 1) := by
      push_cast
      rw [Nat.cast_sub hq1ge1]
      ring
    rw [h2] at h1
    linarith [h1]
  have hlowS : ((q1 : ℚ) - 1) < ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ := by
    rw [hSdiv]
    exact hlow
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have hcardge := odd_branch_card_ge_1412 m q1 q2 hm hsqm hoddm hq1 hodd1 hq2 hodd2
    hMfac hsplit hq1m
  have henv := sum_inv_odd_prime_envelope m.primeFactors.card m.primeFactors hprime hne2 (le_refl _)
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsqm
  have hpow : 2 ^ m.primeFactors.card ≤ m := by
    calc (2 : ℕ) ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by
          rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ = m := hprod
  have hm_big : 8192 ≤ m := by
    have h1 : (2 : ℕ) ^ 1412 ≤ m :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hcardge) hpow
    have h2 : (2 : ℕ) ^ 13 ≤ (2 : ℕ) ^ 1412 :=
      Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have h3 : (2 : ℕ) ^ 13 = 8192 := by norm_num
    omega
  have hsmall : (9 : ℚ) / (2 * (m : ℚ)) ≤ 1 / 1000 := by
    have hmq : ((8192 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_big
    have hden : (2 : ℚ) * ((8192 : ℕ) : ℚ) ≤ 2 * (m : ℚ) := by linarith
    have hposd : (0 : ℚ) < 2 * ((8192 : ℕ) : ℚ) := by norm_num
    calc (9 : ℚ) / (2 * (m : ℚ)) ≤ 9 / (2 * ((8192 : ℕ) : ℚ)) :=
          div_le_div_of_nonneg_left (by norm_num) hposd hden
      _ ≤ 1 / 1000 := by norm_num
  have hbase : (41097501 : ℚ) / 19999000 + 8880 / 19999 = 2499 / 1000 := by norm_num
  by_contra hcon
  have hcardle : m.primeFactors.card ≤ 11141 := by omega
  have hSlt : ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ < (2499 : ℚ) / 1000 := by
    by_cases hc : m.primeFactors.card ≤ 2261
    · have hle : ∑ i ∈ Finset.range (m.primeFactors.card),
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
          ≤ ∑ i ∈ Finset.range 2261,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro i hi
          simp only [Finset.mem_range] at hi ⊢
          omega
        · intro i _ _
          positivity
      have hlt := sum_inv_odd_prime_range_2261_lt
      calc ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹
          ≤ ∑ i ∈ Finset.range (m.primeFactors.card),
              ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := henv
        _ ≤ ∑ i ∈ Finset.range 2261,
              ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := hle
        _ < 41097501 / 19999000 := hlt
        _ < 2499 / 1000 := by norm_num
    · have hcard2261 : 2261 ≤ m.primeFactors.card := by omega
      have hk : 2261 + (m.primeFactors.card - 2261) = m.primeFactors.card := by omega
      have hsplit' := Finset.sum_range_add
        (fun i => ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) 2261
        (m.primeFactors.card - 2261)
      rw [hk] at hsplit'
      have hfilt : ((Finset.range (19998 + 1)).filter (fun q => Nat.Prime q ∧ q ≠ 2)).card ≤ 2261 := by
        have h : ((Finset.range 19999).filter (fun q => Nat.Prime q ∧ q ≠ 2)).card = 2261 :=
          filter_card_odd_primes_19998
        rw [show (19998 : ℕ) + 1 = 19999 from rfl, h]
      have hnth : (19998 : ℕ) < (Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 2261 : ℕ) :=
        nth_ge_of_filter_card_le (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf 19998 2261 hfilt
      have hterm : ∀ j ∈ Finset.range (m.primeFactors.card - 2261),
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (2261 + j) : ℕ) : ℚ)⁻¹
            ≤ (1 : ℚ) / 19999 := by
        intro j hj
        have hmono : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 2261
            ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (2261 + j) :=
          Nat.nth_monotone hinf (by omega)
        have hbig : (19999 : ℕ) ≤
            (Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (2261 + j) : ℕ) := by omega
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hbig)
      have hsum :
          ∑ j ∈ Finset.range (m.primeFactors.card - 2261),
              ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (2261 + j) : ℕ) : ℚ)⁻¹
            ≤ ((m.primeFactors.card - 2261 : ℕ) : ℚ) * (1 / 19999) := by
        calc ∑ j ∈ Finset.range (m.primeFactors.card - 2261),
                ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (2261 + j) : ℕ) : ℚ)⁻¹
              ≤ ∑ _j ∈ Finset.range (m.primeFactors.card - 2261), ((1 : ℚ) / 19999) :=
                Finset.sum_le_sum hterm
          _ = ((m.primeFactors.card - 2261 : ℕ) : ℚ) * (1 / 19999) := by
                simp [Finset.sum_const, nsmul_eq_mul]
      have hnum : (m.primeFactors.card - 2261 : ℕ) ≤ 8880 := by omega
      have hnumq : ((m.primeFactors.card - 2261 : ℕ) : ℚ) * (1 / 19999) ≤ 8880 / 19999 := by
        have h1 : ((m.primeFactors.card - 2261 : ℕ) : ℚ) ≤ 8880 := by exact_mod_cast hnum
        have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℚ) ≤ 1 / 19999)
        linarith [h2]
      have h2261 := sum_inv_odd_prime_range_2261_lt
      have hupper : ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹
          < (41097501 : ℚ) / 19999000 + 8880 / 19999 := by
        linarith [henv, hsplit', hsum, hnumq, h2261]
      calc ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹
          < 41097501 / 19999000 + 8880 / 19999 := hupper
        _ = 2499 / 1000 := hbase
  have hq1lt4 : q1 < 4 := by
    have hq : ((q1 : ℚ) - 1) < (2499 : ℚ) / 1000 := lt_trans hlowS hSlt
    have hnum3 : (2499 : ℚ) / 1000 < 3 := by norm_num
    have h1 : (q1 : ℚ) < 4 := by linarith
    exact_mod_cast h1
  have hq1ge3 : 3 ≤ q1 := by
    have h2le : 2 ≤ q1 := hq1.two_le
    have hq1odd : q1 % 2 = 1 := by
      obtain ⟨k, hk⟩ := hodd1
      omega
    omega
  have hq1eq3 : q1 = 3 := by omega
  have hu := odd_branch_u_exact m q1 q2 hm hsqm hMfac hsplit
  have hSnear : ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ = (5 : ℚ) / 2 - 9 / (2 * (m : ℚ)) := by
    rw [hq1eq3] at hu
    rw [hu]
    norm_num
  have hSge : (2499 : ℚ) / 1000 ≤ ∑ p ∈ m.primeFactors, (p : ℚ)⁻¹ := by
    rw [hSnear]
    have h1 : (5 : ℚ) / 2 - 1 / 1000 = 2499 / 1000 := by norm_num
    linarith [hsmall]
  linarith [hSlt, hSge]
