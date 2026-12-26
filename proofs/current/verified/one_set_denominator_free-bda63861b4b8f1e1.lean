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
theorem one_set_denominator_free (Q : Finset ℕ) (r c d : ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hr : Nat.Prime r) (hlt : ∀ q ∈ Q, q < r) (hd : d ≠ 0)
    (hcd : Nat.Coprime c d) (hrep : (∑ q ∈ Q, (q : ℚ)⁻¹) = (c : ℚ) / d) : ¬ r ∣ d := by
  intro hrd
  by_cases hne : Q.Nonempty
  · have hcom := recip_sum_common_denominator Q hQ hne
    have hDne : ((∏ q ∈ Q, q : ℕ) : ℚ) ≠ 0 := by
      have hpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos (fun q hq => (hQ q hq).pos)
      exact_mod_cast hpos.ne'
    have hdne : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have heq : (c : ℚ) / d
        = ((∑ q ∈ Q, ∏ q' ∈ Q.erase q, q' : ℕ) : ℚ) / ((∏ q ∈ Q, q : ℕ) : ℚ) := by
      rw [← hrep]; exact hcom
    have hnat : c * (∏ q ∈ Q, q) = (∑ q ∈ Q, ∏ q' ∈ Q.erase q, q') * d := by
      have h2 := heq
      field_simp at h2
      have h3 : c * (∏ q ∈ Q, q) = d * (∑ q ∈ Q, ∏ q' ∈ Q.erase q, q') := by
        exact_mod_cast h2
      rw [h3, mul_comm]
    have hrDgen : ∀ (S : Finset ℕ), (∀ a ∈ S, Nat.Prime a) → (∀ a ∈ S, a < r) →
        ¬ r ∣ (∏ a ∈ S, a) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          intro _ _
          intro hdiv
          have h1 : r ∣ 1 := by simpa using hdiv
          have := Nat.le_of_dvd (by norm_num) h1
          have h2 : 2 ≤ r := hr.two_le
          omega
      | insert a s ha ih =>
          intro hS hltS hdiv
          rw [Finset.prod_insert ha] at hdiv
          have hane : ¬ r ∣ a := by
            intro h
            exact absurd (Nat.le_of_dvd (hS a (Finset.mem_insert_self a s)).pos h)
              (not_le_of_gt (hltS a (Finset.mem_insert_self a s)))
          rcases hr.dvd_mul.1 hdiv with h | h
          · exact hane h
          · exact ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
              (fun b hb => hltS b (Finset.mem_insert_of_mem hb)) h
    have hrD : ¬ r ∣ (∏ q ∈ Q, q) := hrDgen Q hQ hlt
    have hcD : r ∣ c * (∏ q ∈ Q, q) := by
      rw [hnat]; exact dvd_mul_of_dvd_right hrd _
    have hrc : r ∣ c := (hr.dvd_mul.1 hcD).resolve_right hrD
    have hgcd : r ∣ Nat.gcd c d := Nat.dvd_gcd hrc hrd
    rw [hcd] at hgcd
    have hle1 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hgcd
    have hge2 : 2 ≤ r := hr.two_le
    omega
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
    rw [hd1] at hrd
    have hle1 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hrd
    have hge2 : 2 ≤ r := hr.two_le
    omega
