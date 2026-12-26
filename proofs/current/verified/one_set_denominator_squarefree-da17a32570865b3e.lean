import Mathlib

open Finset

-- simp.AI include begin: one_set_denominator_squarefree_fact sha256=4dab4dde1993adf4e336a9e5e5dba8b2639791fb7f999ee805c17d6331973261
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
-- simp.AI include end: one_set_denominator_squarefree_fact

-- simp.AI include begin: not_sq_prime_dvd_prod_primeFinset sha256=4cbee17edeb605f69a4f50f4769b91f88a9131722f49ddbf094fe02eb801ca04
private lemma prime_not_dvd_prod_of_forall_ne (S : Finset ℕ) (r : ℕ) (hr : Nat.Prime r)
    (hS : ∀ p ∈ S, Nat.Prime p) (hne : ∀ p ∈ S, p ≠ r) : ¬ r ∣ ∏ p ∈ S, p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hr.ne_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      intro h
      have haP : Nat.Prime a := hS a (Finset.mem_insert_self a s)
      have hane : a ≠ r := hne a (Finset.mem_insert_self a s)
      have hS' : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hne' : ∀ p ∈ s, p ≠ r := fun p hp => hne p (Finset.mem_insert_of_mem hp)
      rcases (hr.dvd_mul).1 h with h1 | h2
      · have : r = a := (Nat.prime_dvd_prime_iff_eq hr haP).1 h1
        exact hane this.symm
      · exact ih hS' hne' h2

theorem not_sq_prime_dvd_prod_primeFinset (P : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hrP : r ∈ P) (hr : Nat.Prime r) : ¬ r ^ 2 ∣ ∏ p ∈ P, p := by
  classical
  intro h2
  have hmul : r * ∏ p ∈ P.erase r, p = ∏ p ∈ P, p := Finset.mul_prod_erase P id hrP
  rw [← hmul] at h2
  obtain ⟨k, hk⟩ := h2
  have hEq : r * ∏ p ∈ P.erase r, p = r * (r * k) := by
    rw [hk]; ring
  have hm : ∏ p ∈ P.erase r, p = r * k := Nat.mul_left_cancel hr.pos hEq
  have hdvd : r ∣ ∏ p ∈ P.erase r, p := ⟨k, hm⟩
  exact prime_not_dvd_prod_of_forall_ne (P.erase r) r hr
    (fun p hp => hP p (Finset.mem_of_mem_erase hp))
    (fun p hp => (Finset.ne_of_mem_erase hp)) hdvd
-- simp.AI include end: not_sq_prime_dvd_prod_primeFinset

theorem one_set_denominator_squarefree (P Q : Finset ℕ) (r a b : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hQne : Q.Nonempty) (hab : Nat.Coprime a b) (hb0 : b ≠ 0) (hrepP : (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b) (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ x ∈ Q, (x : ℚ)⁻¹) = 1) (hr : Nat.Prime r) (hrP : r ∈ P) : ¬ r ^ 2 ∣ b := by
  have hb : b ∣ ∏ p ∈ P, p :=
    one_set_denominator_squarefree_fact P Q r a b hP hQ hQne hab hb0 hrepP hprod hr hrP
  intro h2
  exact not_sq_prime_dvd_prod_primeFinset P r hP hrP hr (dvd_trans h2 hb)
