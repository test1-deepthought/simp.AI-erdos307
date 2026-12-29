import Mathlib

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

theorem sum_inv_lt_30_31_of_card56_max_gt (T : Finset ℕ) (hT : ∀ q ∈ T, Nat.Prime q ∧ 7 ≤ q)
    (hcard : T.card = 56) (hmax : ∃ m ∈ T, 428 < m) :
    ∑ q ∈ T, (q : ℚ)⁻¹ < 30 / 31 := by
  obtain ⟨m, hmT, hmgt⟩ := hmax
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max a 7 + 1)
    refine ⟨p, ⟨hpp, by omega⟩, by omega⟩
  have hpos : ∀ x, (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) x → 0 < x := by
    intro x hx
    exact hx.1.pos
  have heraseT : ∀ q ∈ T.erase m, (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) q :=
    fun q hq => hT q (Finset.mem_of_mem_erase hq)
  have hcarderase : (T.erase m).card = 55 := by
    rw [Finset.card_erase_of_mem hmT, hcard]
  have key := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) hinf hpos 55 (T.erase m)
    (by simpa using hcarderase) heraseT
  have hadd : (m : ℚ)⁻¹ + ∑ p ∈ T.erase m, (p : ℚ)⁻¹ = ∑ p ∈ T, (p : ℚ)⁻¹ :=
    Finset.add_sum_erase T (fun p : ℕ => (p : ℚ)⁻¹) hmT
  have hpm : Nat.Prime m := (hT m hmT).1
  have hm431 : 431 ≤ m := by
    by_contra h
    have h1 : 429 ≤ m := by omega
    have h2 : m ≤ 430 := by omega
    interval_cases m
    · exact (by norm_num : ¬ Nat.Prime 429) hpm
    · exact (by norm_num : ¬ Nat.Prime 430) hpm
  have hm_le : (m : ℚ)⁻¹ ≤ 1 / 431 := by
    have h1 : (431 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm431
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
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
  have hnum : (∑ i ∈ Finset.range 55,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ 7 ≤ p) i : ℕ) : ℚ)⁻¹) + 1 / 431 < 30 / 31 := by
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
      h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44,
      h45, h46, h47, h48, h49, h50, h51, h52, h53, h54]
    norm_num
  linarith [key, hm_le, hnum, hadd]
