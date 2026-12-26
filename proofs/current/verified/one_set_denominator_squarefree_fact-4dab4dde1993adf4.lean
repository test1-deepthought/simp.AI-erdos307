import Mathlib

open Finset

theorem recip_sum_common_denominator_aux (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty) :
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

theorem one_set_denominator_squarefree_fact (P Q : Finset ℕ) (r a b : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hQne : Q.Nonempty) (hab : Nat.Coprime a b) (hb0 : b ≠ 0) (hrepP : (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b) (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ x ∈ Q, (x : ℚ)⁻¹) = 1) (hr : Nat.Prime r) (hrP : r ∈ P) : b ∣ ∏ p ∈ P, p := by
  classical
  have hDne : ((∏ p ∈ P, p : ℕ) : ℚ) ≠ 0 := by
    have hpos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (hP p hp).pos)
    exact_mod_cast hpos.ne'
  by_cases hne : P.Nonempty
  · have hcom := recip_sum_common_denominator_aux P hP hne
    have hbne : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
    have heq : (a : ℚ) / b
        = ((∑ p ∈ P, ∏ p' ∈ P.erase p, p' : ℕ) : ℚ) / ((∏ p ∈ P, p : ℕ) : ℚ) := by
      rw [← hrepP]; exact hcom
    have h2 := heq
    field_simp at h2
    have hnat : a * (∏ p ∈ P, p) = b * (∑ p ∈ P, ∏ p' ∈ P.erase p, p') := by
      exact_mod_cast h2
    have hdvd : b ∣ a * (∏ p ∈ P, p) := by
      rw [hnat]; exact dvd_mul_right b _
    exact Nat.Coprime.dvd_of_dvd_mul_left hab.symm hdvd
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [Finset.sum_empty] at hrepP
    have hq0 : (a : ℚ) / b = 0 := hrepP.symm
    have ha0q : (a : ℚ) = 0 := by
      rcases (div_eq_zero_iff.1 hq0) with h | h
      · exact h
      · exact absurd h (show (b : ℚ) ≠ 0 from by exact_mod_cast hb0)
    have ha0 : a = 0 := by exact_mod_cast ha0q
    have hab0 : Nat.Coprime 0 b := by rw [← ha0]; exact hab
    have hb1 : b = 1 := (Nat.coprime_zero_left b).1 hab0
    rw [hb1]
    exact one_dvd _
