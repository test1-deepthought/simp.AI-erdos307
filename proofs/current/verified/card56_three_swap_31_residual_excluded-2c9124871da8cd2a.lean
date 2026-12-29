import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open Finset

def LA : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277]

def A : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277}

def P (a1 a2 : ℕ) : ℕ := (((A.erase 31).erase a1).erase a2).prod (fun x => x)

theorem LA_nodup : LA.Nodup := by decide
theorem LA_ge7 : ∀ p ∈ LA, 7 ≤ p := by decide
theorem LA_le277 : ∀ p ∈ LA, p ≤ 277 := by decide
theorem A_eq : A = LA.toFinset := by decide

theorem A_sum_lt : (∑ p ∈ A, (1:ℚ)/p) < 99/100 := by
  have h := List.sum_toFinset (fun p : ℕ => (1:ℚ)/p) LA_nodup
  rw [A_eq, h]
  simp only [LA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

theorem card56_three_swap_31_residual_excluded (a1 a2 b1 b2 b3 : ℕ)
    (ha1 : a1 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha2 : a2 ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (ha1_31 : a1 ≠ 31) (ha2_31 : a2 ≠ 31) (hne : a1 ≠ a2)
    (hb1 : 281 ≤ b1) (hb2 : 281 ≤ b2) (hb3 : 281 ≤ b3)
    (h : (∑ p ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ), (1:ℚ)/p)
          - 1/(31:ℚ) - 1/(a1:ℚ) - 1/(a2:ℚ)
          + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ)
          = (30:ℚ)/31 - 900 / (31 * ((((((({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ).erase 31).erase a1).erase a2).prod (fun x => x)) : ℕ) : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ)))
    : False := by
  have h' : (∑ p ∈ A, (1:ℚ)/p)
          - 1/(31:ℚ) - 1/(a1:ℚ) - 1/(a2:ℚ)
          + 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ)
          = (30:ℚ)/31 - 900 / (31 * (P a1 a2 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ)) := h
  have hS_lt : (∑ p ∈ A, (1:ℚ)/p) < 99/100 := A_sum_lt
  have ha1L : a1 ∈ LA := (List.mem_toFinset).mp (by rw [← A_eq]; exact ha1)
  have ha2L : a2 ∈ LA := (List.mem_toFinset).mp (by rw [← A_eq]; exact ha2)
  have ha1_7 : 7 ≤ a1 := LA_ge7 a1 ha1L
  have ha2_7 : 7 ≤ a2 := LA_ge7 a2 ha2L
  have ha1_le : a1 ≤ 277 := LA_le277 a1 ha1L
  have ha2_le : a2 ≤ 277 := LA_le277 a2 ha2L
  have ha1q_pos : (0:ℚ) < (a1:ℚ) := by exact_mod_cast (by omega : 0 < a1)
  have ha2q_pos : (0:ℚ) < (a2:ℚ) := by exact_mod_cast (by omega : 0 < a2)
  have hb1q : (0:ℚ) < (b1:ℚ) := by exact_mod_cast (by omega : 0 < b1)
  have hb2q : (0:ℚ) < (b2:ℚ) := by exact_mod_cast (by omega : 0 < b2)
  have hb3q : (0:ℚ) < (b3:ℚ) := by exact_mod_cast (by omega : 0 < b3)
  have hP_pos : 0 < P a1 a2 := by
    apply Finset.prod_pos
    intro x hx
    have hx1 : x ∈ (A.erase 31).erase a1 := Finset.mem_of_mem_erase hx
    have hx2 : x ∈ A.erase 31 := Finset.mem_of_mem_erase hx1
    have hxA : x ∈ A := Finset.mem_of_mem_erase hx2
    have hxL : x ∈ LA := (List.mem_toFinset).mp (by rw [← A_eq]; exact hxA)
    have h7 := LA_ge7 x hxL
    omega
  have hPq : (0:ℚ) < (P a1 a2 : ℚ) := by exact_mod_cast hP_pos
  have hid : 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(a1:ℚ) + 1/(a2:ℚ)
       = 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ)
         + (900:ℚ)/(31 * (P a1 a2 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ)) := by
    linear_combination -h'
  have hL1 : (1:ℚ)/100 ≤ 1 - (∑ p ∈ A, (1:ℚ)/p) := by linarith [hS_lt]
  have hL2 : (1:ℚ)/277 ≤ 1/(a1:ℚ) := by
    apply one_div_le_one_div_of_le (a := (a1:ℚ)) (b := 277)
    · exact ha1q_pos
    · exact_mod_cast ha1_le
  have hL3 : (1:ℚ)/277 ≤ 1/(a2:ℚ) := by
    apply one_div_le_one_div_of_le (a := (a2:ℚ)) (b := 277)
    · exact ha2q_pos
    · exact_mod_cast ha2_le
  have hLHS : (1:ℚ)/100 + 1/277 + 1/277
       ≤ 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(a1:ℚ) + 1/(a2:ℚ) := by
    linarith [hL1, hL2, hL3]
  have h2b1 : (1:ℚ)/(b1:ℚ) ≤ 1/(281:ℚ) := by
    apply one_div_le_one_div_of_le (a := (281:ℚ)) (b := (b1:ℚ))
    · norm_num
    · exact_mod_cast hb1
  have h2b2 : (1:ℚ)/(b2:ℚ) ≤ 1/(281:ℚ) := by
    apply one_div_le_one_div_of_le (a := (281:ℚ)) (b := (b2:ℚ))
    · norm_num
    · exact_mod_cast hb2
  have h2b3 : (1:ℚ)/(b3:ℚ) ≤ 1/(281:ℚ) := by
    apply one_div_le_one_div_of_le (a := (281:ℚ)) (b := (b3:ℚ))
    · norm_num
    · exact_mod_cast hb3
  have hden : (31:ℚ) * 281 * 281 * 281 ≤ 31 * (P a1 a2 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ) := by
    have hP1 : (1:ℚ) ≤ (P a1 a2 : ℚ) := by exact_mod_cast hP_pos
    have hb1c : (281:ℚ) ≤ (b1:ℚ) := by exact_mod_cast hb1
    have hb2c : (281:ℚ) ≤ (b2:ℚ) := by exact_mod_cast hb2
    have hb3c : (281:ℚ) ≤ (b3:ℚ) := by exact_mod_cast hb3
    have hb12 : (281:ℚ)*281 ≤ (b1:ℚ)*(b2:ℚ) :=
      mul_le_mul hb1c hb2c (by norm_num) (by positivity)
    have hb123 : (281:ℚ)*281*281 ≤ (b1:ℚ)*(b2:ℚ)*(b3:ℚ) := by
      have h1 := mul_le_mul hb12 hb3c (by norm_num : (0:ℚ) ≤ 281) (by positivity)
      simpa [mul_assoc] using h1
    have hP123 : (281:ℚ)*281*281 ≤ (P a1 a2 : ℚ)*(b1:ℚ)*(b2:ℚ)*(b3:ℚ) := by
      have h1 := mul_le_mul hP1 hb123 (by norm_num : (0:ℚ) ≤ 281*281*281) (by positivity)
      simpa [mul_assoc] using h1
    nlinarith [hP123]
  have hinv : (1:ℚ)/(31 * (P a1 a2 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ)) ≤ 1/(31 * 281 * 281 * 281) := by
    apply one_div_le_one_div_of_le
    · norm_num
    · exact hden
  have htiny : (900:ℚ)/(31 * (P a1 a2 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ))
       ≤ 900/(31 * 281 * 281 * 281) := by
    have hp := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℚ) ≤ 900)
    simpa only [mul_one_div] using hp
  have hRHS : (1:ℚ)/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ)
         + (900:ℚ)/(31 * (P a1 a2 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ))
       ≤ 3/281 + 900/(31 * 281 * 281 * 281) := by
    linarith [h2b1, h2b2, h2b3, htiny]
  have hle : (1:ℚ)/100 + 1/277 + 1/277 ≤ 3/281 + 900/(31 * 281 * 281 * 281) := by
    calc (1:ℚ)/100 + 1/277 + 1/277
        ≤ 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(a1:ℚ) + 1/(a2:ℚ) := hLHS
      _ = 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ)
         + (900:ℚ)/(31 * (P a1 a2 : ℚ) * (b1:ℚ) * (b2:ℚ) * (b3:ℚ)) := hid
      _ ≤ 3/281 + 900/(31 * 281 * 281 * 281) := hRHS
  have hgt : (3/281 : ℚ) + 900/(31 * 281 * 281 * 281) < (1:ℚ)/100 + 1/277 + 1/277 := by norm_num
  linarith [hle, hgt]
