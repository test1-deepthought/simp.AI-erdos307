import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open Finset

def LA : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277]

def A : Finset ℕ := LA.toFinset

def P (a : ℕ) : ℕ := (((A.erase 31).erase a).prod (fun x => x))

theorem LA_nodup : LA.Nodup := by decide
theorem LA_ge7 : ∀ p ∈ LA, 7 ≤ p := by decide
theorem LA_le277 : ∀ p ∈ LA, p ≤ 277 := by decide

theorem A_sum_lt : (∑ p ∈ A, (1:ℚ)/p) < 99/100 := by
  have h := List.sum_toFinset (fun p : ℕ => (1:ℚ)/p) LA_nodup
  change (∑ p ∈ LA.toFinset, (1:ℚ)/p) < 99/100
  rw [h]
  simp only [LA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

theorem card56_two_swap_31_residual_excluded (a b1 b2 : ℕ)
    (ha : a ∈ A) (ha31 : a ≠ 31) (hb1 : 281 ≤ b1) (hb2 : 281 ≤ b2)
    (h : (∑ p ∈ A, (1:ℚ)/p) - 1/(31:ℚ) - 1/(a:ℚ) + 1/(b1:ℚ) + 1/(b2:ℚ)
       = (30:ℚ)/31 - (900:ℚ) / (31 * (P a : ℚ) * (b1:ℚ) * (b2:ℚ)))
    : False := by
  have hS_lt : (∑ p ∈ A, (1:ℚ)/p) < 99/100 := A_sum_lt
  have haL : a ∈ LA := (List.mem_toFinset).mp ha
  have ha7 : 7 ≤ a := LA_ge7 a haL
  have ha_le : a ≤ 277 := LA_le277 a haL
  have hapos : (0:ℕ) < a := by omega
  have haq : (0:ℚ) < (a:ℚ) := by exact_mod_cast hapos
  have hb1q : (0:ℚ) < (b1:ℚ) := by exact_mod_cast (by omega : 0 < b1)
  have hb2q : (0:ℚ) < (b2:ℚ) := by exact_mod_cast (by omega : 0 < b2)
  have hP_pos : 0 < P a := by
    apply Finset.prod_pos
    intro x hx
    have hx1 : x ∈ A.erase 31 := Finset.mem_of_mem_erase hx
    have hxA : x ∈ A := Finset.mem_of_mem_erase hx1
    have hxL : x ∈ LA := (List.mem_toFinset).mp hxA
    have h7 := LA_ge7 x hxL
    omega
  have hPq : (0:ℚ) < (P a : ℚ) := by exact_mod_cast hP_pos
  have hid : 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(a:ℚ)
       = 1/(b1:ℚ) + 1/(b2:ℚ) + (900:ℚ)/(31 * (P a : ℚ) * (b1:ℚ) * (b2:ℚ)) := by
    have hh := h
    linear_combination -hh
  have hL1 : (1:ℚ)/100 ≤ 1 - (∑ p ∈ A, (1:ℚ)/p) := by linarith [hS_lt]
  have hL2 : (1:ℚ)/277 ≤ 1/(a:ℚ) := by
    apply one_div_le_one_div_of_le (a := (a:ℚ)) (b := 277)
    · exact haq
    · exact_mod_cast ha_le
  have hLHS : (1:ℚ)/100 + 1/277 ≤ 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(a:ℚ) := by linarith [hL1, hL2]
  have h2b1 : (1:ℚ)/(b1:ℚ) ≤ 1/(281:ℚ) := by
    apply one_div_le_one_div_of_le (a := (281:ℚ)) (b := (b1:ℚ))
    · norm_num
    · exact_mod_cast hb1
  have h2b2 : (1:ℚ)/(b2:ℚ) ≤ 1/(281:ℚ) := by
    apply one_div_le_one_div_of_le (a := (281:ℚ)) (b := (b2:ℚ))
    · norm_num
    · exact_mod_cast hb2
  have hden : (31:ℚ) * 281 * 281 ≤ 31 * (P a : ℚ) * (b1:ℚ) * (b2:ℚ) := by
    have hP1 : (1:ℚ) ≤ (P a : ℚ) := by exact_mod_cast hP_pos
    have hb1c : (281:ℚ) ≤ (b1:ℚ) := by exact_mod_cast hb1
    have hb2c : (281:ℚ) ≤ (b2:ℚ) := by exact_mod_cast hb2
    have hb12 : (281:ℚ)*281 ≤ (b1:ℚ)*(b2:ℚ) :=
      mul_le_mul hb1c hb2c (by norm_num) (by linarith [hb1q])
    have hPprod : (281:ℚ)*281 ≤ (P a : ℚ)*((b1:ℚ)*(b2:ℚ)) := by
      have h1 := mul_le_mul hP1 hb12 (by norm_num : (0:ℚ) ≤ 281*281) (by linarith [hPq])
      simpa using h1
    nlinarith [hPprod, hPq, hb1q, hb2q]
  have hinv : (1:ℚ)/(31 * (P a : ℚ) * (b1:ℚ) * (b2:ℚ)) ≤ 1/(31 * 281 * 281) := by
    apply one_div_le_one_div_of_le
    · norm_num
    · exact hden
  have htiny : (900:ℚ)/(31 * (P a : ℚ) * (b1:ℚ) * (b2:ℚ)) ≤ 900/(31 * 281 * 281) := by
    have hp := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℚ) ≤ 900)
    simpa only [mul_one_div] using hp
  have hRHS : (1:ℚ)/(b1:ℚ) + 1/(b2:ℚ) + (900:ℚ)/(31 * (P a : ℚ) * (b1:ℚ) * (b2:ℚ))
       ≤ 2/281 + 900/(31 * 281 * 281) := by
    linarith [h2b1, h2b2, htiny]
  have hle : (1:ℚ)/100 + 1/277 ≤ 2/281 + 900/(31 * 281 * 281) := by
    calc (1:ℚ)/100 + 1/277
        ≤ 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(a:ℚ) := hLHS
      _ = 1/(b1:ℚ) + 1/(b2:ℚ) + (900:ℚ)/(31 * (P a : ℚ) * (b1:ℚ) * (b2:ℚ)) := hid
      _ ≤ 2/281 + 900/(31 * 281 * 281) := hRHS
  have hgt : (2/281 : ℚ) + 900/(31 * 281 * 281) < (1:ℚ)/100 + 1/277 := by norm_num
  linarith [hle, hgt]
