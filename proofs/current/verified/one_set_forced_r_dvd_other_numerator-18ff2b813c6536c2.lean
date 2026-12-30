import Mathlib

open Finset

theorem not_dvd_sum_erase_prod (P : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hr : r ∈ P) :
    ¬ r ∣ ∑ p ∈ P, ∏ q ∈ P.erase p, q := by
  classical
  have hrp : Nat.Prime r := hP r hr
  have ndvd : ∀ (S : Finset ℕ), (∀ q ∈ S, ¬ r ∣ q) → ¬ r ∣ ∏ q ∈ S, q := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        simp only [Finset.prod_empty]
        intro h
        exact hrp.ne_one (Nat.dvd_one.mp h)
    | insert a S ha ih =>
        intro hq h
        rw [Finset.prod_insert ha] at h
        rcases (Nat.Prime.dvd_mul hrp).mp h with h1 | h2
        · exact hq a (Finset.mem_insert_self a S) h1
        · exact ih (fun q hq' => hq q (Finset.mem_insert_of_mem hq')) h2
  have hMr : ¬ r ∣ ∏ q ∈ P.erase r, q := by
    apply ndvd
    intro q hq hdq
    obtain ⟨hqr, hqP⟩ := Finset.mem_erase.mp hq
    rcases (Nat.dvd_prime (hP q hqP)).mp hdq with h1 | h2
    · exact hrp.ne_one h1
    · exact hqr h2.symm
  intro hdvd
  rw [← Finset.add_sum_erase P (f := fun p => ∏ q ∈ P.erase p, q) hr] at hdvd
  have hsumdvd : r ∣ ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q := by
    apply Finset.dvd_sum
    intro p hp
    obtain ⟨hpr, hpP⟩ := Finset.mem_erase.mp hp
    exact Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_erase.mpr ⟨Ne.symm hpr, hr⟩)
  have hsub : r ∣ (∏ q ∈ P.erase r, q + ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q)
      - ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q := Nat.dvd_sub hdvd hsumdvd
  have heq : (∏ q ∈ P.erase r, q + ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q)
      - ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q = ∏ q ∈ P.erase r, q := by omega
  rw [heq] at hsub
  exact hMr hsub

theorem recip_sum_common_denominator (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty) :
    (∑ p ∈ P, (p : ℚ)⁻¹)
      = ((∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) : ℚ) / ((∏ p ∈ P, p : ℕ) : ℚ) := by
  classical
  have hDpos : 0 < (∏ p ∈ P, p : ℕ) :=
    Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hDne : (((∏ p ∈ P, p : ℕ)) : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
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

theorem recip_sum_denom_padic_clean (P : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hr : r ∈ P) (a b : ℕ) (hb : b ≠ 0) (hab : Nat.Coprime a b)
    (hrep : (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b) :
    r ∣ b ∧ ¬ r ∣ a := by
  classical
  have hrp : Nat.Prime r := hP r hr
  have hPne : P.Nonempty := ⟨r, hr⟩
  have hBpos : 0 < (∏ p ∈ P, p : ℕ) := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hBne : ((∏ p ∈ P, p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hBpos.ne'
  have hsum := recip_sum_common_denominator P hP hPne
  have hAne : ¬ r ∣ (∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) := not_dvd_sum_erase_prod P r hP hr
  have hfrac : ((∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) : ℚ) / ((∏ p ∈ P, p : ℕ) : ℚ)
      = (a : ℚ) / b := by
    rw [← hsum]; exact hrep
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hcross : ((∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) : ℚ) * b
      = (a : ℚ) * ((∏ p ∈ P, p : ℕ) : ℚ) := by
    have h := hfrac
    field_simp at h
    exact h.trans (mul_comm (((∏ q ∈ P, q : ℕ) : ℚ)) (a : ℚ))
  have hnat : (∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) * b = a * (∏ p ∈ P, p : ℕ) := by
    exact_mod_cast hcross
  have hrB : r ∣ (∏ p ∈ P, p : ℕ) := Finset.dvd_prod_of_mem (fun x => x) hr
  have hrdvd : r ∣ (∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) * b := by
    rw [hnat]; exact dvd_mul_of_dvd_right hrB a
  have hrb : r ∣ b := by
    rcases (Nat.Prime.dvd_mul hrp).mp hrdvd with h | h
    · exact absurd h hAne
    · exact h
  refine ⟨hrb, ?_⟩
  intro hra
  have hg : r ∣ Nat.gcd a b := Nat.dvd_gcd hra hrb
  rw [hab] at hg
  exact hrp.ne_one (Nat.dvd_one.mp hg)

theorem one_set_forced_r_dvd_other_numerator
    (P Q : Finset ℕ) (r : ℕ) (hr : Nat.Prime r)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P)
    (a b : ℕ) (hb : b ≠ 0) (hab : Nat.Coprime a b)
    (hrep : (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b)
    (c d : ℕ) (hd : d ≠ 0) (hcd : Nat.Coprime c d)
    (hrepQ : (∑ q ∈ Q, (q : ℚ)⁻¹) = (c : ℚ) / d)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    r ∣ c := by
  obtain ⟨hrb, hra⟩ := recip_sum_denom_padic_clean P r hP hrP a b hb hab hrep
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have h1 : ((a : ℚ) / b) * ((c : ℚ) / d) = 1 := by
    rw [← hrep, ← hrepQ]; exact hprod
  have hfrac : ((a : ℚ) * c) / ((b : ℚ) * d) = 1 := by
    rw [div_mul_div_comm] at h1; exact h1
  have hbmul : ((b : ℚ) * d) ≠ 0 := mul_ne_zero hbq hdq
  have h3 : ((a : ℚ) * c) = ((b : ℚ) * d) := by
    have := (div_eq_iff hbmul).mp hfrac
    simpa using this
  have hnat : a * c = b * d := by exact_mod_cast h3
  have hrac : r ∣ a * c := by
    rw [hnat]; exact dvd_mul_of_dvd_left hrb d
  rcases (Nat.Prime.dvd_mul hr).mp hrac with h | h
  · exact absurd h hra
  · exact h