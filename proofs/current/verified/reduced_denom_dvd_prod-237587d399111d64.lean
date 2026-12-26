import Mathlib

-- simp.AI include begin: recip_sum_common_denominator sha256=de12de57ce86f1fe9890666f16ef9e0dd6406a1da5bd8c6d139ba5613270f58f
open Finset

theorem recip_sum_common_denominator (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty) :
    (∑ p ∈ P, (p : ℚ)⁻¹)
      = ((∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) : ℚ) / ((∏ p ∈ P, p : ℕ) : ℚ) := by
  classical
  have hDpos : 0 < (∏ p ∈ P, p : ℕ) :=
    Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hDne : (((∏ p ∈ P, p : ℕ)) : ℚ) ≠ 0 := by
    exact_mod_cast hDpos.ne'
  have hterm : ∀ p ∈ P, (p : ℚ)⁻¹
      = ((∏ q ∈ P.erase p, q : ℕ) : ℚ) / ((∏ q ∈ P, q : ℕ) : ℚ) := by
    intro p hp
    have hmul : p * ∏ q ∈ P.erase p, q = ∏ q ∈ P, q := Finset.mul_prod_erase P id hp
    have hcast : (p : ℚ) * ((∏ q ∈ P.erase p, q : ℕ) : ℚ) = ((∏ q ∈ P, q : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, hmul]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
    rw [eq_div_iff hDne, ← hcast, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
  calc (∑ x ∈ P, (x : ℚ)⁻¹)
      = ∑ x ∈ P, ((∏ q ∈ P.erase x, q : ℕ) : ℚ) / ((∏ p ∈ P, p : ℕ) : ℚ) :=
        Finset.sum_congr rfl hterm
    _ = (∑ x ∈ P, ((∏ q ∈ P.erase x, q : ℕ) : ℚ)) / ((∏ p ∈ P, p : ℕ) : ℚ) :=
        (Finset.sum_div P (fun x => ((∏ q ∈ P.erase x, q : ℕ) : ℚ))
          ((∏ p ∈ P, p : ℕ) : ℚ)).symm
    _ = ((∑ x ∈ P, ∏ q ∈ P.erase x, q : ℕ) : ℚ) / ((∏ p ∈ P, p : ℕ) : ℚ) := by
        rw [Nat.cast_sum]
-- simp.AI include end: recip_sum_common_denominator
theorem reduced_denom_dvd_prod (Q : Finset ℕ) (c d : ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hd : d ≠ 0) (hcd : Nat.Coprime c d)
    (hrep : (∑ q ∈ Q, (q : ℚ)⁻¹) = (c : ℚ) / d) : d ∣ ∏ q ∈ Q, q := by
  by_cases hne : Q.Nonempty
  · have hcom := recip_sum_common_denominator Q hQ hne
    have hDne : ((∏ q ∈ Q, q : ℕ) : ℚ) ≠ 0 := by
      have hpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos (fun q hq => (hQ q hq).pos)
      exact_mod_cast hpos.ne'
    have hdne : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have heq : (c : ℚ) / d
        = ((∑ q ∈ Q, ∏ q' ∈ Q.erase q, q' : ℕ) : ℚ) / ((∏ q ∈ Q, q : ℕ) : ℚ) := by
      rw [← hrep]; exact hcom
    have h2 := heq
    field_simp at h2
    have hnat : c * (∏ q ∈ Q, q) = d * (∑ q ∈ Q, ∏ q' ∈ Q.erase q, q') := by
      exact_mod_cast h2
    have hdvd : d ∣ c * (∏ q ∈ Q, q) := by
      rw [hnat]; exact dvd_mul_right d _
    exact Nat.Coprime.dvd_of_dvd_mul_left hcd.symm hdvd
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [Finset.sum_empty] at hrep
    have hq0 : (c : ℚ) / d = 0 := hrep.symm
    have hc0q : (c : ℚ) = 0 := by
      rcases (div_eq_zero_iff.1 hq0) with h | h
      · exact h
      · exact absurd h (by exact_mod_cast hd)
    have hc0 : c = 0 := by exact_mod_cast hc0q
    have hcd0 : Nat.Coprime 0 d := by rw [← hc0]; exact hcd
    have hd1 : d = 1 := (Nat.coprime_zero_left d).1 hcd0
    rw [hd1]
    exact one_dvd _
