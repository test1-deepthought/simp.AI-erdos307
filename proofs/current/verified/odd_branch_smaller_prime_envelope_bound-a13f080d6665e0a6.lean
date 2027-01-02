import Mathlib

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

theorem odd_branch_smaller_prime_envelope_bound (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsqm : Squarefree m) (hoddm : Odd m)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hlt : q1 < q2)
    (hsum : q1 + q2 = 2 * m)
    (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) :
    (q1 : ℚ) ≤ 1 + 2 * ∑ i ∈ Finset.range m.primeFactors.card,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := by
  have hm0 : m ≠ 0 := by omega
  have hnodvd : ¬ (2 ∣ m) := by
    obtain ⟨k, hk⟩ := hoddm
    omega
  have hprime : ∀ p ∈ m.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hoddS : ∀ p ∈ m.primeFactors, p ≠ 2 := by
    intro p hp hp2
    exact hnodvd (hp2 ▸ Nat.dvd_of_mem_primeFactors hp)
  have hterm : ∀ s ∈ m.primeFactors, ((m / s : ℕ) : ℚ) = (m : ℚ) * (s : ℚ)⁻¹ := by
    intro s hs
    have hsd : s ∣ m := Nat.dvd_of_mem_primeFactors hs
    have hs0 : (s : ℚ) ≠ 0 := by
      have hne : s ≠ 0 := (hprime s hs).ne_zero
      exact_mod_cast hne
    have h1 : s * (m / s) = m := Nat.mul_div_cancel' hsd
    have h1q : ((m / s : ℕ) : ℚ) * (s : ℚ) = (m : ℚ) := by
      have hc := congrArg (fun x : ℕ => (x : ℚ)) h1
      simpa [Nat.cast_mul, mul_comm] using hc
    calc ((m / s : ℕ) : ℚ) = ((m / s : ℕ) : ℚ) * ((s : ℚ) * (s : ℚ)⁻¹) := by
            rw [mul_inv_cancel₀ hs0, mul_one]
      _ = (((m / s : ℕ) : ℚ) * (s : ℚ)) * (s : ℚ)⁻¹ := by ring
      _ = (m : ℚ) * (s : ℚ)⁻¹ := by rw [h1q]
  have hder : ((∑ s ∈ m.primeFactors, m / s : ℕ) : ℚ)
      = (m : ℚ) * ∑ s ∈ m.primeFactors, (s : ℚ)⁻¹ := by
    rw [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s hs => hterm s hs)
  have hstep : (∑ s ∈ m.primeFactors, (s : ℚ)⁻¹)
      ≤ ∑ i ∈ Finset.range m.primeFactors.card,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    sum_inv_odd_prime_envelope m.primeFactors.card m.primeFactors hprime hoddS le_rfl
  have hmq : (0 : ℚ) ≤ (m : ℚ) := by positivity
  have hprodQ : (q1 : ℚ) * (q2 : ℚ) = (m : ℚ) + 2 * ((∑ s ∈ m.primeFactors, m / s : ℕ) : ℚ) := by
    have hc := congrArg (fun x : ℕ => (x : ℚ)) hprod
    push_cast at hc
    simpa using hc
  have hupper : (q1 : ℚ) * (q2 : ℚ)
      ≤ (m : ℚ) + 2 * (m : ℚ) * ∑ i ∈ Finset.range m.primeFactors.card,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ := by
    rw [hprodQ, hder]
    have h2 : 2 * ((m : ℚ) * ∑ s ∈ m.primeFactors, (s : ℚ)⁻¹)
        ≤ 2 * ((m : ℚ) * ∑ i ∈ Finset.range m.primeFactors.card,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) := by
      have h3 := mul_le_mul_of_nonneg_left hstep hmq
      nlinarith [h3]
    nlinarith [h2]
  have hq1m : q1 < m := by omega
  have hlow : (m : ℚ) * (q1 : ℚ) ≤ (q1 : ℚ) * (q2 : ℚ) := by
    have hmle : m ≤ q2 := by omega
    have hmleq : (m : ℚ) ≤ (q2 : ℚ) := by exact_mod_cast hmle
    have hq1nonneg : (0 : ℚ) ≤ (q1 : ℚ) := by positivity
    have h4 : (q1 : ℚ) * (m : ℚ) ≤ (q1 : ℚ) * (q2 : ℚ) :=
      mul_le_mul_of_nonneg_left hmleq hq1nonneg
    rw [mul_comm (m : ℚ) (q1 : ℚ)]
    exact h4
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hfinal : (m : ℚ) * (q1 : ℚ) ≤ (m : ℚ) * (1 + 2 * ∑ i ∈ Finset.range m.primeFactors.card,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) := by
    nlinarith [hlow, hupper]
  exact le_of_mul_le_mul_left hfinal hmpos
