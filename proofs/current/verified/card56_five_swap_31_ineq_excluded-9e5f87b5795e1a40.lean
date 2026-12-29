import Mathlib
open Finset

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def A : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277}

def AY : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,231,233,239,241,251,257,263,269,271,277}

theorem A_sum_lt : (∑ p ∈ A, (1:ℚ)/p) < 99/100 := by
  change (∑ p ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ), (1:ℚ)/p) < 99/100
  norm_num [Finset.sum_insert]

theorem A_le277 : ∀ p ∈ A, p ≤ 277 := by decide
theorem A_posA : ∀ p ∈ A, 0 < p := by decide
theorem AY_le277 : ∀ p ∈ AY, p ≤ 277 := by decide
theorem AY_posA : ∀ p ∈ AY, 0 < p := by decide

theorem card56_five_swap_31_ineq_excluded (x y z w b1 b2 b3 b4 b5 : ℕ)
    (hx : x ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (hy : y ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,231,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (hz : z ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (hw : w ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ))
    (hb1 : 281 ≤ b1) (hb2 : 281 ≤ b2) (hb3 : 281 ≤ b3) (hb4 : 281 ≤ b4) (hb5 : 281 ≤ b5)
    (h : 1 - (∑ p ∈ ({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277} : Finset ℕ), (1:ℚ)/p) + 1/(x:ℚ) + 1/(y:ℚ) + 1/(z:ℚ) + 1/(w:ℚ)
        ≤ 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ) + 900/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ))) : False := by
  have h' : 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(x:ℚ) + 1/(y:ℚ) + 1/(z:ℚ) + 1/(w:ℚ)
        ≤ 1/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ) + 900/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ)) := h
  have hxA : x ∈ A := hx
  have hzA : z ∈ A := hz
  have hwA : w ∈ A := hw
  have hyAY : y ∈ AY := hy
  have hL1 : (1:ℚ)/100 ≤ 1 - (∑ p ∈ A, (1:ℚ)/p) := by linarith [A_sum_lt]
  have h2x : (1:ℚ)/277 ≤ 1/(x:ℚ) := by
    apply one_div_le_one_div_of_le (a := (x:ℚ)) (b := 277)
    · exact_mod_cast A_posA x hxA
    · exact_mod_cast A_le277 x hxA
  have h2y : (1:ℚ)/277 ≤ 1/(y:ℚ) := by
    apply one_div_le_one_div_of_le (a := (y:ℚ)) (b := 277)
    · exact_mod_cast AY_posA y hyAY
    · exact_mod_cast AY_le277 y hyAY
  have h2z : (1:ℚ)/277 ≤ 1/(z:ℚ) := by
    apply one_div_le_one_div_of_le (a := (z:ℚ)) (b := 277)
    · exact_mod_cast A_posA z hzA
    · exact_mod_cast A_le277 z hzA
  have h2w : (1:ℚ)/277 ≤ 1/(w:ℚ) := by
    apply one_div_le_one_div_of_le (a := (w:ℚ)) (b := 277)
    · exact_mod_cast A_posA w hwA
    · exact_mod_cast A_le277 w hwA
  have hb1q : (281:ℚ) ≤ (b1:ℚ) := by exact_mod_cast hb1
  have hb2q : (281:ℚ) ≤ (b2:ℚ) := by exact_mod_cast hb2
  have hb3q : (281:ℚ) ≤ (b3:ℚ) := by exact_mod_cast hb3
  have hb4q : (281:ℚ) ≤ (b4:ℚ) := by exact_mod_cast hb4
  have hb5q : (281:ℚ) ≤ (b5:ℚ) := by exact_mod_cast hb5
  have hb12 : (281:ℚ)*281 ≤ (b1:ℚ)*(b2:ℚ) :=
    mul_le_mul hb1q hb2q (by norm_num) (by positivity)
  have hb123 : (281:ℚ)*281*281 ≤ (b1:ℚ)*(b2:ℚ)*(b3:ℚ) := by
    have hh := mul_le_mul hb12 hb3q (by norm_num : (0:ℚ) ≤ 281) (by positivity)
    simpa [mul_assoc] using hh
  have hb1234 : (281:ℚ)*281*281*281 ≤ (b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ) := by
    have hh := mul_le_mul hb123 hb4q (by norm_num : (0:ℚ) ≤ 281) (by positivity)
    simpa [mul_assoc] using hh
  have hb12345 : (281:ℚ)*281*281*281*281 ≤ (b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ) := by
    have hh := mul_le_mul hb1234 hb5q (by norm_num : (0:ℚ) ≤ 281) (by positivity)
    simpa [mul_assoc] using hh
  have hden : (31:ℚ)*(281:ℚ)^5 ≤ 31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ) := by
    have h1 : (281:ℚ)^5 = (281:ℚ)*281*281*281*281 := by norm_num
    rw [h1]
    have hm := mul_le_mul_of_nonneg_left hb12345 (by norm_num : (0:ℚ) ≤ 31)
    nlinarith [hm]
  have hinv : (1:ℚ)/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ)) ≤ 1/(31*(281:ℚ)^5) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact hden
  have htiny : (900:ℚ)/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ)) ≤ 900/(31*(281:ℚ)^5) := by
    have hp := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℚ) ≤ 900)
    simpa only [mul_one_div] using hp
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
  have h2b4 : (1:ℚ)/(b4:ℚ) ≤ 1/(281:ℚ) := by
    apply one_div_le_one_div_of_le (a := (281:ℚ)) (b := (b4:ℚ))
    · norm_num
    · exact_mod_cast hb4
  have h2b5 : (1:ℚ)/(b5:ℚ) ≤ 1/(281:ℚ) := by
    apply one_div_le_one_div_of_le (a := (281:ℚ)) (b := (b5:ℚ))
    · norm_num
    · exact_mod_cast hb5
  have hRHS : (1:ℚ)/(b1:ℚ) + 1/(b2:ℚ) + 1/(b3:ℚ) + 1/(b4:ℚ) + 1/(b5:ℚ)
        + 900/(31*(b1:ℚ)*(b2:ℚ)*(b3:ℚ)*(b4:ℚ)*(b5:ℚ))
       ≤ 5/281 + 900/(31*(281:ℚ)^5) := by
    linarith [h2b1, h2b2, h2b3, h2b4, h2b5, htiny]
  have hLHS : (1:ℚ)/100 + 4/277
       ≤ 1 - (∑ p ∈ A, (1:ℚ)/p) + 1/(x:ℚ) + 1/(y:ℚ) + 1/(z:ℚ) + 1/(w:ℚ) := by
    linarith [hL1, h2x, h2y, h2z, h2w]
  have hgt : (5/281 : ℚ) + 900/(31*(281:ℚ)^5) < (1:ℚ)/100 + 4/277 := by norm_num
  linarith [h', hLHS, hRHS, hgt]
