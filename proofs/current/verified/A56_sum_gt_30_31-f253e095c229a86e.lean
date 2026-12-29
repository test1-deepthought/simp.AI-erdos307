
import Mathlib
open Finset
set_option maxRecDepth 1000000

def A56 : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277}

def LA56 : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277]

theorem LA56_nodup : LA56.Nodup := by decide
theorem A56_eq : A56 = LA56.toFinset := by decide

theorem A56_sum_gt_30_31 : (30:ℚ)/31 < (∑ p ∈ A56, (1:ℚ)/p) := by
  have h := List.sum_toFinset (fun p : ℕ => (1:ℚ)/p) LA56_nodup
  rw [A56_eq]
  change (30:ℚ)/31 < (∑ p ∈ LA56.toFinset, (1:ℚ)/p)
  rw [h]
  simp only [LA56, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
