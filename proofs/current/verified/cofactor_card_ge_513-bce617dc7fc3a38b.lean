import Mathlib

-- simp.AI include begin: giuga_branch_card_ge_514 sha256=aeb60f4e9f097f5b5a9bbdcbcdf6f49da3538b8354c1d9e5aa598cfbce6e7b71
set_option maxRecDepth 400000
set_option maxHeartbeats 3000000

-- simp.AI include begin: cofactor_card_ge_199 sha256=c9f7f3fe6293c46f514e78729cc87521379ed12749b250635b74cd77ba487673
-- simp.AI include begin: giuga_branch_card_ge_200 sha256=a01076b8cd006eb937ecc530a83911eada5e3a4c0f9a95fff75b3d3c742620f8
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

-- simp.AI include begin: sum_inv_odd_prime_range_199_lt sha256=17baa397217e4fd700759f33dfe38dbcd4e9f764a6c2f5b07aa02e3565abe1fa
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

set_option maxRecDepth 400000 in set_option maxHeartbeats 3000000 in
theorem sum_inv_odd_prime_range_199_lt :
    ∑ i ∈ Finset.range 199,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 19 / 10 := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)
      = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have h137 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137 = 797 := by
    have hc : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 797 = 137 := by decide
    have hm : Nat.Prime 797 ∧ (797 : ℕ) ≠ 2 := by norm_num
    rw [← hc]
    exact Nat.nth_count hm
  have h138 : ∑ i ∈ Finset.range 138,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 5 / 3 := by
    have h := sum_inv_odd_prime_range_138_lt
    have h0 : (0 : ℚ) < 4 / ((3 : ℚ) ^ 78) := by positivity
    linarith
  have htail : ∑ i ∈ Finset.range 61,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (i + 138) : ℕ) : ℚ)⁻¹
      ≤ 61 / 797 := by
    have hge : ∀ i ∈ Finset.range 61,
        (797 : ℚ) ≤ ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (i + 138) : ℕ) : ℚ) := by
      intro i hi
      have hi61 : i < 61 := Finset.mem_range.mp hi
      have hle : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137
          ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (i + 138) :=
        Nat.nth_monotone hinf (by omega)
      rw [h137] at hle
      exact_mod_cast hle
    calc ∑ i ∈ Finset.range 61,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (i + 138) : ℕ) : ℚ)⁻¹
        ≤ ∑ i ∈ Finset.range 61, (797 : ℚ)⁻¹ := by
          apply Finset.sum_le_sum
          intro i hi
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (hge i hi)
      _ = 61 / 797 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
  have hadd := Finset.sum_range_add (fun i : ℕ =>
    ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) 138 61
  have h199 : 138 + 61 = 199 := by norm_num
  rw [h199] at hadd
  have hshift : ∑ x ∈ Finset.range 61,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (138 + x) : ℕ) : ℚ)⁻¹
      = ∑ i ∈ Finset.range 61,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (i + 138) : ℕ) : ℚ)⁻¹ := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm 138 i]
  rw [hadd, hshift]
  linarith
-- simp.AI include end: sum_inv_odd_prime_range_199_lt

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

theorem giuga_branch_card_ge_200 (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    200 ≤ M.primeFactors.card := by
  by_contra hlt
  push_neg at hlt
  have hT : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have h2ne : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hpe
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    rw [hpe] at hpdvd
    exact hodd.not_two_dvd_nat hpdvd
  have hcard199 : M.primeFactors.card ≤ 199 := by omega
  have hS : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 19 / 10 :=
    lt_of_le_of_lt (sum_inv_odd_prime_envelope 199 M.primeFactors hT h2ne hcard199)
      sum_inv_odd_prime_range_199_lt
  have hinv := inv_sum_eq_div M hM hsq
  have hval : ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / (M : ℚ) < 19 / 10 := by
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
  have hMltq : (M : ℚ) < 40 := by
    rw [div_lt_iff₀ hMpos] at hval
    linarith
  have hMlt : M < 40 := by exact_mod_cast hMltq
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
  have hcard3 : M.primeFactors.card ≤ 3 := by
    by_contra h4
    push_neg at h4
    have hpow : 3 ^ (4 : ℕ) ≤ 3 ^ M.primeFactors.card :=
      Nat.pow_le_pow_right (by norm_num) h4
    have h81 : (81 : ℕ) ≤ 3 ^ M.primeFactors.card := by
      norm_num at hpow ⊢
      exact hpow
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
  exact not_deriv_two_mul_sub_four_card_le_fifteen M hsq hodd hcard2 (by omega) h
-- simp.AI include end: giuga_branch_card_ge_200

theorem cofactor_card_ge_199 (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hr : r ∈ M.primeFactors) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    199 ≤ (M / r).primeFactors.card := by
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hdiv : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hAeq : M = r * (M / r) := (Nat.mul_div_cancel' hdiv).symm
  have hcop : Nat.Coprime r (M / r) := by
    rw [hrprime.coprime_iff_not_dvd]
    intro hd
    have h2 : r * r ∣ M := by
      rw [hAeq]
      exact Nat.mul_dvd_mul_left r hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq r) hrprime h2
  have hr0 : M / r ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hAeq
    omega
  have hpf : M.primeFactors = {r} ∪ (M / r).primeFactors := by
    conv_lhs => rw [hAeq]
    rw [Nat.primeFactors_mul hrprime.ne_zero hr0]
    rw [hrprime.primeFactors]
  have hdisj : Disjoint ({r} : Finset ℕ) (M / r).primeFactors := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact (hrprime.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hmem)
  have hcardM : M.primeFactors.card = (M / r).primeFactors.card + 1 := by
    rw [hpf, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  have h200 := giuga_branch_card_ge_200 M hsq hM hodd h
  omega
-- simp.AI include end: cofactor_card_ge_199

-- simp.AI include begin: sum_inv_odd_prime_range_513_lt sha256=2f2f4d2092171d710431e79a1167cdd132f709b09addbb30a8b40edbfae55fd1
-- simp.AI include begin: sum_inv_odd_prime_range_199_lt sha256=17baa397217e4fd700759f33dfe38dbcd4e9f764a6c2f5b07aa02e3565abe1fa
-- simp.AI include begin: sum_inv_odd_prime_range_138_lt sha256=5d997241d9d43f93ec371b0667ff01f03be8eeb552c206b2e7514b872655122a
theorem sum_inv_odd_prime_range_513_lt :
    ∑ i ∈ Finset.range 513,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 2 - 4 / ((3 : ℚ) ^ 16) := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)
      = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have h137 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137 = 797 :=
    nth_of_count_138 (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137 797 (by norm_num) (by decide)
  have h198 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 198 = 1223 :=
    nth_of_count_138 (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 198 1223 (by norm_num) (by decide)
  have h138 : ∑ i ∈ Finset.range 138,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 5 / 3 := by
    have h := sum_inv_odd_prime_range_138_lt
    have h0 : (0 : ℚ) < 4 / ((3 : ℚ) ^ 78) := by positivity
    linarith
  have htail1 : ∑ x ∈ Finset.range 61,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (138 + x) : ℕ) : ℚ)⁻¹
      ≤ 61 / 797 := by
    have hge : ∀ x ∈ Finset.range 61,
        (797 : ℚ) ≤ ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (138 + x) : ℕ) : ℚ) := by
      intro x hx
      have hle : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137
          ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (138 + x) :=
        Nat.nth_monotone hinf (by omega)
      rw [h137] at hle
      exact_mod_cast hle
    calc ∑ x ∈ Finset.range 61,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (138 + x) : ℕ) : ℚ)⁻¹
        ≤ ∑ x ∈ Finset.range 61, (797 : ℚ)⁻¹ := by
          apply Finset.sum_le_sum
          intro x hx
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (hge x hx)
      _ = 61 / 797 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
  have htail2 : ∑ x ∈ Finset.range 314,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (199 + x) : ℕ) : ℚ)⁻¹
      ≤ 314 / 1223 := by
    have hge : ∀ x ∈ Finset.range 314,
        (1223 : ℚ) ≤ ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (199 + x) : ℕ) : ℚ) := by
      intro x hx
      have hle : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 198
          ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (199 + x) :=
        Nat.nth_monotone hinf (by omega)
      rw [h198] at hle
      exact_mod_cast hle
    calc ∑ x ∈ Finset.range 314,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (199 + x) : ℕ) : ℚ)⁻¹
        ≤ ∑ x ∈ Finset.range 314, (1223 : ℚ)⁻¹ := by
          apply Finset.sum_le_sum
          intro x hx
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (hge x hx)
      _ = 314 / 1223 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
  have h1 := Finset.sum_range_add (fun i : ℕ =>
    ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) 138 61
  have h2 := Finset.sum_range_add (fun i : ℕ =>
    ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) 199 314
  have h199 : 138 + 61 = 199 := by norm_num
  have h513 : 199 + 314 = 513 := by norm_num
  rw [h199] at h1
  rw [h513] at h2
  have hnum : (5 / 3 : ℚ) + 61 / 797 + 314 / 1223 < 2 - 4 / ((3 : ℚ) ^ 16) := by norm_num
  rw [h2, h1]
  linarith
-- simp.AI include end: sum_inv_odd_prime_range_513_lt
theorem giuga_branch_card_ge_514 (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    514 ≤ M.primeFactors.card := by
  by_contra hlt
  push_neg at hlt
  have hT : ∀ p ∈ M.primeFactors, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have h2ne : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hpe
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    rw [hpe] at hpdvd
    exact hodd.not_two_dvd_nat hpdvd
  have hcard513 : M.primeFactors.card ≤ 513 := by omega
  have h3q : ((3 : ℚ) ^ 16) = 43046721 := by norm_num
  have hS : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 2 - 4 / ((3 : ℚ) ^ 16) :=
    lt_of_le_of_lt (sum_inv_odd_prime_envelope 513 M.primeFactors hT h2ne hcard513)
      sum_inv_odd_prime_range_513_lt
  have hinv := inv_sum_eq_div M hM hsq
  have hval : ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / (M : ℚ)
      < 2 - 4 / ((3 : ℚ) ^ 16) := by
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
  rw [h3q] at hval
  have hMltq : (M : ℚ) < 43046721 := by linarith
  have hMlt : M < 43046721 := by exact_mod_cast hMltq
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
-- simp.AI include end: giuga_branch_card_ge_514
set_option maxRecDepth 400000
set_option maxHeartbeats 3000000

theorem cofactor_card_ge_513 (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hr : r ∈ M.primeFactors) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    513 ≤ (M / r).primeFactors.card := by
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hdiv : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hAeq : M = r * (M / r) := (Nat.mul_div_cancel' hdiv).symm
  have hcop : Nat.Coprime r (M / r) := by
    rw [hrprime.coprime_iff_not_dvd]
    intro hd
    have h2 : r * r ∣ M := by
      rw [hAeq]
      exact Nat.mul_dvd_mul_left r hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq r) hrprime h2
  have hr0 : M / r ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hAeq
    omega
  have hpf : M.primeFactors = {r} ∪ (M / r).primeFactors := by
    conv_lhs => rw [hAeq]
    rw [Nat.primeFactors_mul hrprime.ne_zero hr0]
    rw [hrprime.primeFactors]
  have hdisj : Disjoint ({r} : Finset ℕ) (M / r).primeFactors := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact (hrprime.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hmem)
  have hcardM : M.primeFactors.card = (M / r).primeFactors.card + 1 := by
    rw [hpf, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  have h514 := giuga_branch_card_ge_514 M hsq hM hodd h
  omega
