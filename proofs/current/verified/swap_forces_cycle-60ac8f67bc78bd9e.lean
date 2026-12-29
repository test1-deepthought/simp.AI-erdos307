import Mathlib

-- simp.AI include begin: one_set_cycle_swap sha256=454578125ca8ab37a8b1f763dc89686f9fd091933ac17f30fd59b246c1e213fc
-- simp.AI include begin: one_set_two_sided_coupling sha256=fed1bc3c30d8f5d0aef8b34befc93c4ac546a7fc699de6cfb41d44f84039b53f
-- simp.AI include begin: one_set_normal_form_sum_bound sha256=659ff8eb86b495b5a30bd44bf21ef90555f446170ec7383f16971a778f6adf85
-- one_set_normal_form_sum_bound moved to end of file (after its dependencies)

-- simp.AI include begin: recip_sum_denom_p_adic sha256=15ab0c18671365ebbfb52f34f2891e7572b4ae1c069ebc3c723e70bc6412143d
-- recip_sum_denom_p_adic: reduced denominator divisible by the maximal prime r, numerator coprime to r.

-- simp.AI include begin: not_dvd_sum_erase_prod sha256=190f09ebd4eadb423291198d9b40c10908f259999d67bcd8ac7360b44340ae5c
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
      - ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q :=
    Nat.dvd_sub hdvd hsumdvd
  have heq : (∏ q ∈ P.erase r, q + ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q)
      - ∑ p ∈ P.erase r, ∏ q ∈ P.erase p, q = ∏ q ∈ P.erase r, q := by
    omega
  rw [heq] at hsub
  exact hMr hsub
-- simp.AI include end: not_dvd_sum_erase_prod

-- simp.AI include begin: recip_sum_common_denominator sha256=de12de57ce86f1fe9890666f16ef9e0dd6406a1da5bd8c6d139ba5613270f58f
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

theorem recip_sum_denom_p_adic (P : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hr : r ∈ P)
    (hmax : ∀ s ∈ P, s ≤ r) :
    ∃ a b : ℕ, Nat.Coprime a b ∧ (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b ∧ r ∣ b ∧ ¬ r ∣ a := by
  classical
  set N : ℕ := ∑ p ∈ P, ∏ q ∈ P.erase p, q with hN
  set D : ℕ := ∏ p ∈ P, p with hD
  have hne : P.Nonempty := ⟨r, hr⟩
  have hDpos : 0 < D := by
    rw [hD]; exact Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hrN : ¬ r ∣ N := by
    rw [hN]; exact not_dvd_sum_erase_prod P r hP hr
  have hNne : N ≠ 0 := by
    intro h0
    exact hrN (by rw [h0]; exact dvd_zero r)
  have hS : (∑ p ∈ P, (p : ℚ)⁻¹) = (N : ℚ) / (D : ℚ) := by
    rw [hN, hD]; exact recip_sum_common_denominator P hP hne
  have hrD : r ∣ D := by
    rw [hD]; exact Finset.dvd_prod_of_mem (fun x => x) hr
  have hgpos : 0 < Nat.gcd N D := Nat.gcd_pos_of_pos_left D (Nat.pos_of_ne_zero hNne)
  set g : ℕ := Nat.gcd N D with hg
  have hgN : g ∣ N := by rw [hg]; exact Nat.gcd_dvd_left N D
  have hgD : g ∣ D := by rw [hg]; exact Nat.gcd_dvd_right N D
  have hNg : g * (N / g) = N := Nat.mul_div_cancel' hgN
  have hDg : g * (D / g) = D := Nat.mul_div_cancel' hgD
  have hgpos' : 0 < N.gcd D := by rw [← hg]; exact hgpos
  have hcop : Nat.Coprime (N / g) (D / g) := by
    simpa [hg] using Nat.coprime_div_gcd_div_gcd (m := N) (n := D) hgpos'
  have hrg : ¬ r ∣ g := by
    intro h; exact hrN (dvd_trans h hgN)
  have hrpr : Nat.Prime r := hP r hr
  have hv : r ∣ D / g := by
    rw [← hDg] at hrD
    exact (hrpr.dvd_mul.mp hrD).resolve_left hrg
  have hv2 : ¬ r ∣ N / g := by
    intro h
    exact hrN (by rw [← hNg]; exact dvd_mul_of_dvd_right h g)
  refine ⟨N / g, D / g, hcop, ?_, hv, hv2⟩
  rw [hS]
  have hNq : (N : ℚ) = (g : ℚ) * ((N / g : ℕ) : ℚ) := by exact_mod_cast hNg.symm
  have hDq : (D : ℚ) = (g : ℚ) * ((D / g : ℕ) : ℚ) := by exact_mod_cast hDg.symm
  rw [hNq, hDq]
  have hgq_nat : g ≠ 0 := by omega
  have hDgq_nat : D / g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hDg; omega
  have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgq_nat
  have hDgq : ((D / g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDgq_nat
  field_simp
-- simp.AI include end: recip_sum_denom_p_adic

-- simp.AI include begin: one_set_swap_form_forced sha256=88f42d1edf7ef0acc28154981c8c6c0f49a0a9598e8748d4db7045578516bf81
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
-- simp.AI include end: recip_sum_denom_padic_clean


theorem one_set_swap_form_forced (P Q : Finset ℕ) (r a b : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hrP : r ∈ P) (hb : b ≠ 0) (hab : Nat.Coprime a b) (hrepP : (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b) (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) : r ∣ b ∧ ¬ r ∣ a ∧ (∑ q ∈ Q, (q : ℚ)⁻¹) = (b : ℚ) / (a : ℚ) := by
  have h1 := recip_sum_denom_padic_clean P r hP hrP a b hb hab hrepP
  refine ⟨h1.1, h1.2, ?_⟩
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have haq : (a : ℚ) ≠ 0 := by
    intro h0
    rw [hrepP, h0] at hprod
    simp only [Nat.cast_zero, zero_div, zero_mul] at hprod
    exact zero_ne_one hprod
  have h2 : (a : ℚ) * (∑ q ∈ Q, (q : ℚ)⁻¹) = (b : ℚ) := by
    have h := hprod
    rw [hrepP, div_mul_eq_mul_div, div_eq_iff hbq] at h
    simpa using h
  rw [eq_div_iff haq, mul_comm]
  exact h2
-- simp.AI include end: one_set_swap_form_forced

-- simp.AI include begin: one_set_numerator_eq_prod_Q sha256=bdac8b9c52909f7274338c1f711e80585c6bace6cd545d0bb21bf724499061ed
-- one_set_numerator_eq_prod_Q: reduced numerator of the largest-prime side equals prod Q

-- simp.AI include begin: one_set_numerator_eq_prod_div_gcd sha256=e2e0f670eb9b6f0ec2dd4a32bd19bc34feb6d06d9e0adb2ef360f127bf52ea63
-- simp.AI include begin: one_set_general_sym_sum_dvd sha256=d666ec5b3a158dc72e5a3fcafcf08415ec94139c924f26e6fb64717462db8c18
-- simp.AI include begin: one_set_three_prime_other_sum_dvd sha256=a34b7a5b42388b884269314ca2c104ba585ce6434970d0c67134003905afebdc
-- simp.AI include begin: recip_sum_denom_p_adic sha256=15ab0c18671365ebbfb52f34f2891e7572b4ae1c069ebc3c723e70bc6412143d
-- recip_sum_denom_p_adic: reduced denominator divisible by the maximal prime r, numerator coprime to r.

-- simp.AI include begin: not_dvd_sum_erase_prod sha256=190f09ebd4eadb423291198d9b40c10908f259999d67bcd8ac7360b44340ae5c
theorem one_set_three_prime_other_sum_dvd (P Q : Finset ℕ) (r q1 q2 q3 : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hr : Nat.Prime r) (hrP : r ∈ P) (hmaxP : ∀ s ∈ P, s ≤ r)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3)
    (hne12 : q1 ≠ q2) (hne13 : q1 ≠ q3) (hne23 : q2 ≠ q3) (hQeq : Q = {q1, q2, q3})
    (hlt : ∀ s ∈ Q, s < r)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ x ∈ Q, (x : ℚ)⁻¹) = 1) :
    r ∣ q1 * q2 + q1 * q3 + q2 * q3 := by
  obtain ⟨a, b, hab, hrepP, hrb, hra⟩ := recip_sum_denom_p_adic P r hP hrP hmaxP
  have hb : b ≠ 0 := by
    rintro rfl
    have hpos : (0 : ℚ) < ∑ p ∈ P, (p : ℚ)⁻¹ := by
      refine Finset.sum_pos (fun p hp => ?_) ⟨r, hrP⟩
      exact inv_pos.mpr (by exact_mod_cast (hP p hp).pos)
    rw [hrepP] at hpos
    simp at hpos
  have hq1pos : q1 ≠ 0 := hq1.ne_zero
  have hq2pos : q2 ≠ 0 := hq2.ne_zero
  have hq3pos : q3 ≠ 0 := hq3.ne_zero
  have hnot1 : q1 ∉ ({q2, q3} : Finset ℕ) := by simp [hne12, hne13]
  have hSQ : (∑ x ∈ Q, (x : ℚ)⁻¹) =
      ((q1 * q2 + q1 * q3 + q2 * q3 : ℕ) : ℚ) / ((q1 * q2 * q3 : ℕ) : ℚ) := by
    rw [hQeq, Finset.sum_insert hnot1, Finset.sum_pair hne23]
    have h1 : (q1 : ℚ) ≠ 0 := by exact_mod_cast hq1pos
    have h2 : (q2 : ℚ) ≠ 0 := by exact_mod_cast hq2pos
    have h3 : (q3 : ℚ) ≠ 0 := by exact_mod_cast hq3pos
    push_cast
    field_simp
    ring
  have hmul : ((a : ℚ) / b) *
      (((q1 * q2 + q1 * q3 + q2 * q3 : ℕ) : ℚ) / ((q1 * q2 * q3 : ℕ) : ℚ)) = 1 := by
    rw [← hrepP, ← hSQ]; exact hprod
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hdq : ((q1 * q2 * q3 : ℕ) : ℚ) ≠ 0 := by
    have : q1 * q2 * q3 ≠ 0 := by positivity
    exact_mod_cast this
  have hnatq : ((a * (q1 * q2 + q1 * q3 + q2 * q3) : ℕ) : ℚ) =
      ((b * (q1 * q2 * q3) : ℕ) : ℚ) := by
    have h3 := hmul
    field_simp at h3
    rw [Nat.cast_mul, Nat.cast_mul]
    exact h3
  have hnat : a * (q1 * q2 + q1 * q3 + q2 * q3) = b * (q1 * q2 * q3) := by
    exact_mod_cast hnatq
  have hq1lt : q1 < r := hlt q1 (by rw [hQeq]; simp)
  have hq2lt : q2 < r := hlt q2 (by rw [hQeq]; simp)
  have hq3lt : q3 < r := hlt q3 (by rw [hQeq]; simp)
  have hpair1 : ¬ r ∣ q1 := by
    intro h; have := Nat.le_of_dvd hq1.pos h; omega
  have hpair2 : ¬ r ∣ q2 := by
    intro h; have := Nat.le_of_dvd hq2.pos h; omega
  have hpair3 : ¬ r ∣ q3 := by
    intro h; have := Nat.le_of_dvd hq3.pos h; omega
  have hrd : ¬ r ∣ q1 * q2 * q3 := by
    intro hdvd
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h | h
    · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
      · exact hpair1 h
      · exact hpair2 h
    · exact hpair3 h
  have hcop_ra : Nat.Coprime r a := by
    have hdiv : Nat.gcd r a ∣ r := Nat.gcd_dvd_left r a
    rcases (Nat.dvd_prime hr).1 hdiv with hh | hh
    · exact hh
    · exact absurd (hh ▸ Nat.gcd_dvd_right r a) hra
  have hAc : r ∣ a * (q1 * q2 + q1 * q3 + q2 * q3) := by
    rw [hnat]; exact dvd_mul_of_dvd_left hrb _
  exact hcop_ra.dvd_of_dvd_mul_left hAc
-- simp.AI include end: one_set_three_prime_other_sum_dvd

theorem one_set_general_sym_sum_dvd (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ q ∈ Q, Nat.Prime q) (hr : Nat.Prime r) (hrP : r ∈ P) (hrQ : r ∉ Q)
    (hmaxP : ∀ s ∈ P, s ≤ r) (hlt : ∀ s ∈ Q, s < r)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ x ∈ Q, (x : ℚ)⁻¹) = 1) :
    r ∣ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x := by
  classical
  by_cases hQne : Q.Nonempty
  · obtain ⟨a, b, hab, hrepP, hrb, hra⟩ := recip_sum_denom_p_adic P r hP hrP hmaxP
    have hb : b ≠ 0 := by
      rintro rfl
      have hpos : (0 : ℚ) < ∑ p ∈ P, (p : ℚ)⁻¹ := by
        refine Finset.sum_pos (fun p hp => ?_) ⟨r, hrP⟩
        exact inv_pos.mpr (by exact_mod_cast (hP p hp).pos)
      rw [hrepP] at hpos
      simp at hpos
    set E : ℕ := ∑ q ∈ Q, ∏ x ∈ Q.erase q, x with hE
    set N : ℕ := ∏ p ∈ Q, p with hN
    have hNpos : 0 < N := by
      rw [hN]
      exact Finset.prod_pos (fun p hp => (hQ p hp).pos)
    have hSQ : (∑ x ∈ Q, (x : ℚ)⁻¹) = (E : ℚ) / (N : ℚ) := by
      rw [hE, hN]
      exact recip_sum_common_denominator Q hQ hQne
    have hmul : ((a : ℚ) / b) * ((E : ℚ) / (N : ℚ)) = 1 := by
      rw [← hrepP, ← hSQ]
      exact hprod
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have hnatq : ((a * E : ℕ) : ℚ) = ((b * N : ℕ) : ℚ) := by
      have h3 := hmul
      field_simp at h3
      rw [Nat.cast_mul, Nat.cast_mul]
      exact h3
    have hnat : a * E = b * N := by exact_mod_cast hnatq
    have hcop_ra : Nat.Coprime r a := by
      have hdiv : Nat.gcd r a ∣ r := Nat.gcd_dvd_left r a
      rcases (Nat.dvd_prime hr).1 hdiv with hh | hh
      · exact hh
      · exact absurd (hh ▸ Nat.gcd_dvd_right r a) hra
    have hAc : r ∣ a * E := by
      rw [hnat]
      exact dvd_mul_of_dvd_left hrb N
    exact hcop_ra.dvd_of_dvd_mul_left hAc
  · have hQ0 : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQne
    rw [hQ0] at hprod
    simp at hprod
-- simp.AI include end: one_set_general_sym_sum_dvd

theorem one_set_numerator_eq_prod_div_gcd (P Q : Finset ℕ) (r a b : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hQne : Q.Nonempty)
    (hab : Nat.Coprime a b) (hrepP : (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ x ∈ Q, (x : ℚ)⁻¹) = 1) :
    a * Nat.gcd (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) (∏ x ∈ Q, x) = ∏ x ∈ Q, x := by
  classical
  have hPne : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hP0
    rw [hP0] at hprod
    simp at hprod
  have hPpos : (0 : ℚ) < ∑ p ∈ P, (p : ℚ)⁻¹ := by
    refine Finset.sum_pos (fun p hp => ?_) hPne
    exact inv_pos.mpr (by exact_mod_cast (hP p hp).pos)
  have hb : b ≠ 0 := by
    rintro rfl
    rw [hrepP] at hPpos
    simp at hPpos
  have haq : (a : ℚ) ≠ 0 := by
    intro h0
    rw [hrepP, h0] at hPpos
    simp at hPpos
  have ha : a ≠ 0 := by
    intro h0
    exact haq (by rw [h0]; simp)
  set E : ℕ := ∑ q ∈ Q, ∏ x ∈ Q.erase q, x with hE
  set N : ℕ := ∏ x ∈ Q, x with hN
  have hNpos : 0 < N := by
    rw [hN]
    exact Finset.prod_pos (fun q hq => (hQ q hq).pos)
  have hSQ : (∑ x ∈ Q, (x : ℚ)⁻¹) = (E : ℚ) / (N : ℚ) := by
    rw [hE, hN]
    exact recip_sum_common_denominator Q hQ hQne
  have hmul : ((a : ℚ) / b) * ((E : ℚ) / (N : ℚ)) = 1 := by
    rw [← hrepP, ← hSQ]
    exact hprod
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hnatq : ((a * E : ℕ) : ℚ) = ((b * N : ℕ) : ℚ) := by
    have h3 := hmul
    field_simp at h3
    rw [Nat.cast_mul, Nat.cast_mul]
    exact h3
  have hnat : a * E = b * N := by exact_mod_cast hnatq
  have haN : a ∣ N := by
    have hdvd : a ∣ b * N := ⟨E, hnat.symm⟩
    exact hab.dvd_of_dvd_mul_left hdvd
  obtain ⟨N1, hN1⟩ := haN
  have hapos : 0 < a := Nat.pos_of_ne_zero ha
  have hE1 : E = b * N1 := by
    have h1 : a * E = a * (b * N1) := by
      rw [hnat, hN1]; ring
    exact Nat.mul_left_cancel hapos h1
  have hg : Nat.gcd E N = N1 := by
    rw [hE1, hN1, Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one hab.symm, one_mul]
  rw [hE, hN]
  change a * Nat.gcd E N = N
  rw [hg, hN1]
-- simp.AI include end: one_set_numerator_eq_prod_div_gcd

-- simp.AI include begin: coprime_sym_sum_prod sha256=c4e561adee49602c04d3a0cb5536409dbfa04f0a2acc1a9e0a06e52ca6a7aeee
theorem coprime_sym_sum_prod (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q) :
    Nat.Coprime (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) (∏ x ∈ Q, x) := by
  classical
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have key : ∀ (T : Finset ℕ), p ∣ ∏ x ∈ T, x → ∃ x ∈ T, p ∣ x := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro h
        exact absurd h (by simpa using Nat.Prime.not_dvd_one hp)
    | insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha] at h
        rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨x, hx, hpx⟩ := ih h2
          exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩
  have hpE : p ∣ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x :=
    dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hpN : p ∣ ∏ x ∈ Q, x := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  obtain ⟨x, hxQ, hpx⟩ := key Q hpN
  have hxp : p = x := (Nat.prime_dvd_prime_iff_eq hp (hQ x hxQ)).mp hpx
  have hpQ : p ∈ Q := hxp ▸ hxQ
  have hsum : ∑ q ∈ Q, ∏ x ∈ Q.erase q, x
      = (∏ x ∈ Q.erase p, x) + ∑ q ∈ Q.erase p, ∏ x ∈ Q.erase q, x :=
    (Finset.add_sum_erase Q (fun q => ∏ x ∈ Q.erase q, x) hpQ).symm
  have hterm : ∀ q ∈ Q.erase p, p ∣ ∏ x ∈ Q.erase q, x := by
    intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hpinq : p ∈ Q.erase q := Finset.mem_erase.mpr ⟨Ne.symm hqp, hpQ⟩
    exact Finset.dvd_prod_of_mem (fun y => y) hpinq
  have hsum2 : p ∣ ∑ q ∈ Q.erase p, ∏ x ∈ Q.erase q, x := Finset.dvd_sum hterm
  have hprod : p ∣ ∏ x ∈ Q.erase p, x := by
    rw [hsum] at hpE
    have hd := Nat.dvd_sub hpE hsum2
    have heq : ((∏ x ∈ Q.erase p, x) + ∑ q ∈ Q.erase p, ∏ x ∈ Q.erase q, x)
        - (∑ q ∈ Q.erase p, ∏ x ∈ Q.erase q, x) = ∏ x ∈ Q.erase p, x := by omega
    rwa [heq] at hd
  have hnot : ¬ p ∣ ∏ x ∈ Q.erase p, x := by
    intro hd
    obtain ⟨y, hy, hpy⟩ := key (Q.erase p) hd
    have hyprime : Nat.Prime y := hQ y (Finset.mem_of_mem_erase hy)
    have hpy' : p = y := (Nat.prime_dvd_prime_iff_eq hp hyprime).mp hpy
    exact (Finset.notMem_erase p Q) (hpy' ▸ hy)
  exact hnot hprod
-- simp.AI include end: coprime_sym_sum_prod

theorem one_set_numerator_eq_prod_Q (P Q : Finset ℕ) (r a b : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hQne : Q.Nonempty)
    (hab : Nat.Coprime a b)
    (hrepP : (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ x ∈ Q, (x : ℚ)⁻¹) = 1) :
    a = ∏ x ∈ Q, x := by
  have h := one_set_numerator_eq_prod_div_gcd P Q r a b hP hQ hQne hab hrepP hprod
  have hg : Nat.gcd (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) (∏ x ∈ Q, x) = 1 :=
    coprime_sym_sum_prod Q hQ
  rw [hg, mul_one] at h
  exact h
-- simp.AI include end: one_set_numerator_eq_prod_Q

-- simp.AI include begin: one_set_denominator_eq_sym_sum sha256=1b42cbc5ae7cbd29181e0d53dd0e4d6a8c8eecbed7b708c143c6976e7d8e5ce8
-- one_set_denominator_eq_sym_sum

-- simp.AI include begin: one_set_numerator_eq_prod_Q sha256=bdac8b9c52909f7274338c1f711e80585c6bace6cd545d0bb21bf724499061ed
-- one_set_numerator_eq_prod_Q: reduced numerator of the largest-prime side equals prod Q

-- simp.AI include begin: one_set_numerator_eq_prod_div_gcd sha256=e2e0f670eb9b6f0ec2dd4a32bd19bc34feb6d06d9e0adb2ef360f127bf52ea63
-- simp.AI include begin: one_set_general_sym_sum_dvd sha256=d666ec5b3a158dc72e5a3fcafcf08415ec94139c924f26e6fb64717462db8c18
-- simp.AI include begin: one_set_three_prime_other_sum_dvd sha256=a34b7a5b42388b884269314ca2c104ba585ce6434970d0c67134003905afebdc
-- simp.AI include begin: recip_sum_denom_p_adic sha256=15ab0c18671365ebbfb52f34f2891e7572b4ae1c069ebc3c723e70bc6412143d
-- recip_sum_denom_p_adic: reduced denominator divisible by the maximal prime r, numerator coprime to r.

-- simp.AI include begin: not_dvd_sum_erase_prod sha256=190f09ebd4eadb423291198d9b40c10908f259999d67bcd8ac7360b44340ae5c
theorem one_set_recip_sum_exchange (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q) :
    (∑ q ∈ Q, (q : ℚ)⁻¹)
      = ((∑ q ∈ Q, ∏ x ∈ Q.erase q, x : ℕ) : ℚ) / ((∏ x ∈ Q, x : ℕ) : ℚ) := by
  classical
  have hN0 : ((∏ x ∈ Q, x : ℕ) : ℚ) ≠ 0 := by
    have hcast : ((∏ x ∈ Q, x : ℕ) : ℚ) = ∏ x ∈ Q, (x : ℚ) := by push_cast; try rfl
    rw [hcast]
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => by exact_mod_cast (hQ q hq).ne_zero)
  rw [eq_div_iff hN0]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hprod : ((∏ x ∈ Q, x : ℕ) : ℚ) = (q : ℚ) * ((∏ x ∈ Q.erase q, x : ℕ) : ℚ) := by
    have h' : (∏ x ∈ Q, x : ℕ) = q * ∏ x ∈ Q.erase q, x :=
      (Finset.mul_prod_erase Q (fun x => x) hq).symm
    calc ((∏ x ∈ Q, x : ℕ) : ℚ) = ((q * ∏ x ∈ Q.erase q, x : ℕ) : ℚ) := by rw [h']
      _ = (q : ℚ) * ((∏ x ∈ Q.erase q, x : ℕ) : ℚ) := by push_cast; try rfl
  rw [hprod]
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hQ q hq).ne_zero
  field_simp
-- simp.AI include end: one_set_recip_sum_exchange

theorem one_set_denominator_eq_sym_sum (P Q : Finset ℕ) (r a b : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hQne : Q.Nonempty)
    (hab : Nat.Coprime a b) (hb0 : b ≠ 0)
    (hrepP : (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ x ∈ Q, (x : ℚ)⁻¹) = 1) :
    b = ∑ q ∈ Q, ∏ x ∈ Q.erase q, x := by
  have ha : a = ∏ x ∈ Q, x := one_set_numerator_eq_prod_Q P Q r a b hP hQ hQne hab hrepP hprod
  have hE := one_set_recip_sum_exchange Q hQ
  have hN0 : ((∏ x ∈ Q, x : ℕ) : ℚ) ≠ 0 := by
    have hcast : ((∏ x ∈ Q, x : ℕ) : ℚ) = ∏ x ∈ Q, (x : ℚ) := by push_cast; try rfl
    rw [hcast]
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => by exact_mod_cast (hQ q hq).ne_zero)
  have haq : (a : ℚ) ≠ 0 := by rw [ha]; exact hN0
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hSQ : (∑ q ∈ Q, (q : ℚ)⁻¹) = (b : ℚ) / (a : ℚ) := by
    rw [eq_div_iff haq, mul_comm]
    have h := hprod
    rw [hrepP] at h
    field_simp at h
    simpa [one_div] using h
  have h2 : ((∑ q ∈ Q, ∏ x ∈ Q.erase q, x : ℕ) : ℚ) / ((∏ x ∈ Q, x : ℕ) : ℚ)
      = (b : ℚ) / ((∏ x ∈ Q, x : ℕ) : ℚ) := by
    rw [← hE, hSQ, ha]
  field_simp at h2
  exact_mod_cast h2.symm
-- simp.AI include end: one_set_denominator_eq_sym_sum

-- simp.AI include begin: one_set_sym_sum_ge_r sha256=829ac4dbca32edc8e4e2e2c89e925d7fee60ee83633269c831d7d447dc689601
theorem one_set_sym_sum_ge_r (Q : Finset ℕ) (r : ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hQne : Q.Nonempty) (hr : 0 < r)
    (hdiv : r ∣ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x) :
    r ≤ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x := by
  refine Nat.le_of_dvd ?_ hdiv
  refine Finset.sum_pos ?_ hQne
  intro q hq
  refine Finset.prod_pos ?_
  intro x hx
  have hxQ : x ∈ Q := Finset.mem_of_mem_erase hx
  have hx2 : 2 ≤ x := (hQ x hxQ).two_le
  omega
-- simp.AI include end: one_set_sym_sum_ge_r

theorem one_set_normal_form_sum_bound (P Q : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hrP : r ∈ P) (hrQ : r ∉ Q) (hQne : Q.Nonempty)
    (hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    ∃ a b : ℕ, Nat.Coprime a b ∧ (∑ p ∈ P, (p : ℚ)⁻¹) = (a : ℚ) / b ∧
      a = ∏ x ∈ Q, x ∧ b = ∑ q ∈ Q, ∏ x ∈ Q.erase q, x ∧
      r ∣ b ∧ r ≤ b := by
  have hrprime : Nat.Prime r := hP r hrP
  have hmaxP : ∀ s ∈ P, s ≤ r := fun s hs => hmax s (Or.inl hs)
  obtain ⟨a, b, hab, hrepP, hrb, hra⟩ := recip_sum_denom_p_adic P r hP hrP hmaxP
  have hb0 : b ≠ 0 := by
    intro hb0'
    have hpos : (0 : ℚ) < ∑ p ∈ P, (p : ℚ)⁻¹ := by
      refine Finset.sum_pos (fun p hp => ?_) ⟨r, hrP⟩
      exact inv_pos.mpr (by exact_mod_cast (hP p hp).pos)
    rw [hrepP, hb0'] at hpos
    simp at hpos
  obtain ⟨h1, h2, h3⟩ := one_set_swap_form_forced P Q r a b hP hrP hb0 hab hrepP hprod
  have haeq : a = ∏ x ∈ Q, x :=
    one_set_numerator_eq_prod_Q P Q r a b hP hQ hQne hab hrepP hprod
  have hbeq : b = ∑ q ∈ Q, ∏ x ∈ Q.erase q, x :=
    one_set_denominator_eq_sym_sum P Q r a b hP hQ hQne hab hb0 hrepP hprod
  have hge : r ≤ b := by
    rw [hbeq]
    exact one_set_sym_sum_ge_r Q r hQ hQne hrprime.pos (by rw [← hbeq]; exact h1)
  exact ⟨a, b, hab, hrepP, haeq, hbeq, h1, hge⟩
-- simp.AI include end: one_set_normal_form_sum_bound

theorem one_set_two_sided_coupling (P Q : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hrP : r ∈ P) (hrQ : r ∉ Q) (hQne : Q.Nonempty)
    (hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    ∃ g : ℕ, 0 < g ∧ (∑ p ∈ P, ∏ q ∈ P.erase p, q) = g * (∏ q ∈ Q, q) ∧
      (∏ p ∈ P, p) = g * (∑ x ∈ Q, ∏ y ∈ Q.erase x, y) := by
  classical
  set NP : ℕ := ∑ p ∈ P, ∏ q ∈ P.erase p, q with hNP
  set DP : ℕ := ∏ p ∈ P, p with hDP
  set EQ : ℕ := ∑ x ∈ Q, ∏ y ∈ Q.erase x, y with hEQ
  set NQ : ℕ := ∏ x ∈ Q, x with hNQ
  obtain ⟨a, b, hab, hrepP, haeq, hbeq, _, _⟩ :=
    one_set_normal_form_sum_bound P Q r hP hQ hrP hrQ hQne hmax hprod
  have hPne : P.Nonempty := ⟨r, hrP⟩
  have hDPpos : 0 < DP := by
    rw [hDP]
    exact Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hbpos : 0 < b := by
    rw [hbeq]
    refine Finset.sum_pos (fun q hq => ?_) hQne
    exact Finset.prod_pos (fun y hy => (hQ y (Finset.mem_of_mem_erase hy)).pos)
  have hapos : 0 < a := by
    rw [haeq]
    exact Finset.prod_pos (fun x hx => (hQ x hx).pos)
  have hDPne : DP ≠ 0 := hDPpos.ne'
  have hbne : b ≠ 0 := hbpos.ne'
  have hSP : (∑ p ∈ P, (p : ℚ)⁻¹) = (NP : ℚ) / (DP : ℚ) := by
    rw [hNP, hDP]
    exact recip_sum_common_denominator P hP hPne
  have hfrac : (NP : ℚ) / (DP : ℚ) = (a : ℚ) / (b : ℚ) := by
    rw [← hSP]
    exact hrepP
  have hDPq : ((DP : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hDPne
  have hbq : ((b : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hbne
  have hcrossq : (NP : ℚ) * (b : ℚ) = (a : ℚ) * (DP : ℚ) :=
    (div_eq_div_iff hDPq hbq).mp hfrac
  have hcross : NP * b = a * DP := by
    have h := hcrossq
    push_cast at h
    exact_mod_cast h
  have hadvd : a ∣ NP := hab.dvd_of_dvd_mul_right ⟨DP, hcross⟩
  obtain ⟨k, hk⟩ := hadvd
  have hkDP : k * b = DP := by
    have h1 : a * (k * b) = a * DP := by
      rw [← mul_assoc, ← hk, hcross]
    exact Nat.eq_of_mul_eq_mul_left hapos h1
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, zero_mul] at hkDP
      omega
    · exact hpos
  have haNQ : a = NQ := haeq.trans hNQ.symm
  have hbEQ : b = EQ := hbeq.trans hEQ.symm
  refine ⟨k, hkpos, ?_, ?_⟩
  · calc NP = a * k := hk
      _ = NQ * k := by rw [haNQ]
      _ = k * NQ := mul_comm _ _
  · calc DP = k * b := hkDP.symm
      _ = k * EQ := by rw [hbEQ]
-- simp.AI include end: one_set_two_sided_coupling

theorem one_set_cycle_swap (P Q : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hrP : r ∈ P) (hrQ : r ∉ Q)
    (hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    (∑ p ∈ P, ∏ q ∈ P.erase p, q) = ∏ q ∈ Q, q ∧
      (∑ x ∈ Q, ∏ y ∈ Q.erase x, y) = ∏ p ∈ P, p := by
  have hQne : Q.Nonempty := by
    rcases Q.eq_empty_or_nonempty with h | h
    · rw [h] at hprod
      simp at hprod
    · exact h
  obtain ⟨g, hgpos, hNP, hDP⟩ :=
    one_set_two_sided_coupling P Q r hP hQ hrP hrQ hQne hmax hprod
  have hcop : Nat.Coprime (∑ p ∈ P, ∏ q ∈ P.erase p, q) (∏ p ∈ P, p) :=
    coprime_sym_sum_prod P hP
  have hgDP : g ∣ (∏ p ∈ P, p) := ⟨∑ x ∈ Q, ∏ y ∈ Q.erase x, y, hDP⟩
  have hgNP : g ∣ (∑ p ∈ P, ∏ q ∈ P.erase p, q) := ⟨∏ q ∈ Q, q, hNP⟩
  have hg1 : g ∣ 1 := by
    have h := Nat.dvd_gcd hgNP hgDP
    rwa [hcop.gcd_eq_one] at h
  have hg1' : g = 1 := Nat.dvd_one.mp hg1
  constructor
  · rw [hNP, hg1', one_mul]
  · rw [hDP, hg1', one_mul]
-- simp.AI include end: one_set_cycle_swap

-- simp.AI include begin: one_set_sides_disjoint sha256=3c349178b6932ba8735c5a037e9fa2498a3430696d9d114d3b526eb2abcf24f3
theorem one_set_sides_disjoint (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P) (hrQ : r ∉ Q) (hQne : Q.Nonempty)
    (hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    ∀ s ∈ P, s ∉ Q := by
  set M : ℕ := ∏ p ∈ P, p with hM
  set N : ℕ := ∏ q ∈ Q, q with hN
  set SP : ℕ := ∑ p ∈ P, ∏ x ∈ P.erase p, x with hSP
  set SQ : ℕ := ∑ q ∈ Q, ∏ x ∈ Q.erase q, x with hSQ
  have htermP : ∀ p ∈ P, (M : ℚ) * (p : ℚ)⁻¹ = ((∏ x ∈ P.erase p, x : ℕ) : ℚ) := by
    intro p hp
    have h1 : p * (∏ x ∈ P.erase p, x) = M := by
      rw [hM]
      exact Finset.mul_prod_erase P (fun x => x) hp
    have hp0 : (p : ℚ) ≠ 0 := by
      have hp' : p ≠ 0 := (hP p hp).ne_zero
      exact_mod_cast hp'
    have h2 : (M : ℚ) = (p : ℚ) * ((∏ x ∈ P.erase p, x : ℕ) : ℚ) := by
      rw [← h1]
      push_cast
      ring
    rw [h2, mul_right_comm, mul_inv_cancel₀ hp0, one_mul]
  have htermQ : ∀ q ∈ Q, (N : ℚ) * (q : ℚ)⁻¹ = ((∏ x ∈ Q.erase q, x : ℕ) : ℚ) := by
    intro q hq
    have h1 : q * (∏ x ∈ Q.erase q, x) = N := by
      rw [hN]
      exact Finset.mul_prod_erase Q (fun x => x) hq
    have hq0 : (q : ℚ) ≠ 0 := by
      have hq' : q ≠ 0 := (hQ q hq).ne_zero
      exact_mod_cast hq'
    have h2 : (N : ℚ) = (q : ℚ) * ((∏ x ∈ Q.erase q, x : ℕ) : ℚ) := by
      rw [← h1]
      push_cast
      ring
    rw [h2, mul_right_comm, mul_inv_cancel₀ hq0, one_mul]
  have hMA : (M : ℚ) * (∑ p ∈ P, (p : ℚ)⁻¹) = (SP : ℚ) := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ P, (M : ℚ) * (p : ℚ)⁻¹
        = ∑ p ∈ P, ((∏ x ∈ P.erase p, x : ℕ) : ℚ) := Finset.sum_congr rfl htermP
      _ = (SP : ℚ) := by
          rw [hSP]
          push_cast
          rfl
  have hNB : (N : ℚ) * (∑ q ∈ Q, (q : ℚ)⁻¹) = (SQ : ℚ) := by
    rw [Finset.mul_sum]
    calc ∑ q ∈ Q, (N : ℚ) * (q : ℚ)⁻¹
        = ∑ q ∈ Q, ((∏ x ∈ Q.erase q, x : ℕ) : ℚ) := Finset.sum_congr rfl htermQ
      _ = (SQ : ℚ) := by
          rw [hSQ]
          push_cast
          rfl
  have hcopP : Nat.Coprime SP M := by
    rw [hSP, hM]
    exact coprime_sym_sum_prod P hP
  have hcopQ : Nat.Coprime SQ N := by
    rw [hSQ, hN]
    exact coprime_sym_sum_prod Q hQ
  have hrat : (SP : ℚ) * (SQ : ℚ) = (M : ℚ) * (N : ℚ) := by
    calc (SP : ℚ) * (SQ : ℚ)
        = ((M : ℚ) * (∑ p ∈ P, (p : ℚ)⁻¹)) * ((N : ℚ) * (∑ q ∈ Q, (q : ℚ)⁻¹)) := by
            rw [hMA, hNB]
      _ = (M : ℚ) * (N : ℚ) * ((∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) := by ring
      _ = (M : ℚ) * (N : ℚ) := by rw [hprod, mul_one]
  have hMN : SP * SQ = M * N := by
    have h1 : ((SP * SQ : ℕ) : ℚ) = ((M * N : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact hrat
    exact Nat.cast_injective h1
  have hMpos : 0 < M := by
    rw [hM]
    exact Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hNpos : 0 < N := by
    rw [hN]
    exact Finset.prod_pos (fun q hq => (hQ q hq).pos)
  have hMNne : M * N ≠ 0 := Nat.mul_ne_zero (ne_of_gt hMpos) (ne_of_gt hNpos)
  have hSPne : SP ≠ 0 := by
    intro h
    apply hMNne
    rw [← hMN, h, Nat.zero_mul]
  have hSQne : SQ ≠ 0 := by
    intro h
    apply hMNne
    rw [← hMN, h, Nat.mul_zero]
  have hSPdvd : SP ∣ N := by
    have h : SP ∣ M * N := ⟨SQ, by rw [← hMN]⟩
    exact hcopP.dvd_of_dvd_mul_left h
  have hSQdvd : SQ ∣ M := by
    have h : SQ ∣ N * M := ⟨SP, by rw [mul_comm SQ SP, hMN, mul_comm M N]⟩
    exact hcopQ.dvd_of_dvd_mul_left h
  obtain ⟨k, hk⟩ := hSPdvd
  obtain ⟨j, hj⟩ := hSQdvd
  have hpos : 0 < SP * SQ := Nat.mul_pos (Nat.pos_of_ne_zero hSPne) (Nat.pos_of_ne_zero hSQne)
  have hjk : j * k = 1 := by
    have h1 : (SP * SQ) * 1 = (SP * SQ) * (j * k) := by
      rw [mul_one]
      calc SP * SQ = M * N := hMN
        _ = (SQ * j) * (SP * k) := by rw [hj, hk]
        _ = (SP * SQ) * (j * k) := by ring
    exact (Nat.eq_of_mul_eq_mul_left hpos h1).symm
  have hj1 : j = 1 := by
    have h : j ∣ 1 := ⟨k, hjk.symm⟩
    have hle : j ≤ 1 := Nat.le_of_dvd (by norm_num) h
    have hpos : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0] at hjk
        simp at hjk
      · exact h0
    omega
  have hk1 : k = 1 := by
    have h : k ∣ 1 := ⟨j, by rw [mul_comm]; exact hjk.symm⟩
    have hle : k ≤ 1 := Nat.le_of_dvd (by norm_num) h
    have hpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hjk
        simp at hjk
      · exact h0
    omega
  have hMeq : M = SQ := by rw [hj, hj1, mul_one]
  have hNeq : N = SP := by rw [hk, hk1, mul_one]
  intro s hsP hsQ
  have hsM : s ∣ M := by
    rw [hM]
    exact Finset.dvd_prod_of_mem (f := fun x : ℕ => x) hsP
  have hsN : s ∣ N := by
    rw [hN]
    exact Finset.dvd_prod_of_mem (f := fun x : ℕ => x) hsQ
  have hsSP : s ∣ SP := by
    rw [← hNeq]
    exact hsN
  have hg : s ∣ Nat.gcd SP M := Nat.dvd_gcd hsSP hsM
  rw [hcopP.gcd_eq_one] at hg
  have hle : s ≤ 1 := Nat.le_of_dvd (by norm_num) hg
  have h2 : 2 ≤ s := (hP s hsP).two_le
  omega
-- simp.AI include end: one_set_sides_disjoint

theorem swap_forces_cycle (P Q : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hrP : r ∈ P) (hrQ : r ∉ Q)
    (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    ∃ M N : ℕ, 2 ≤ M ∧ 2 ≤ N ∧ Nat.Coprime M N ∧ Squarefree M ∧ Squarefree N ∧
      (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M := by
  classical
  have hQne : Q.Nonempty := by
    rcases Q.eq_empty_or_nonempty with h | h
    · exfalso
      rw [h] at hprod
      simp at hprod
    · exact h
  have hmax : ∀ s, (s ∈ P ∨ s ∈ Q) → s ≤ r := by
    intro s hs
    rcases hs with h | h
    · exact hmaxP s h
    · exact hmaxQ s h
  have hdisj := one_set_sides_disjoint P Q r hP hQ hrP hrQ hQne hmax hprod
  obtain ⟨hc1, hc2⟩ := one_set_cycle_swap P Q r hP hQ hrP hrQ hmax hprod
  refine ⟨∏ p ∈ P, p, ∏ q ∈ Q, q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hle : r ≤ ∏ p ∈ P, p :=
      Finset.single_le_prod (f := fun p : ℕ => p)
        (fun p hp => (hP p hp).one_lt.le) hrP
    have h2r : 2 ≤ r := (hP r hrP).two_le
    omega
  · obtain ⟨q0, hq0⟩ := hQne
    have hle : q0 ≤ ∏ q ∈ Q, q :=
      Finset.single_le_prod (f := fun q : ℕ => q)
        (fun q hq => (hQ q hq).one_lt.le) hq0
    have h2q : 2 ≤ q0 := (hQ q0 hq0).two_le
    omega
  · apply Nat.Coprime.prod_right
    intro q hq
    apply Nat.Coprime.prod_left
    intro p hp
    exact (Nat.coprime_primes (hP p hp) (hQ q hq)).mpr
      (fun hpq => hdisj p hp (hpq ▸ hq))
  · have hpf : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP
    rw [← hpf]
    exact Nat.squarefree_prod_primeFactors _
  · have hpf : (∏ q ∈ Q, q).primeFactors = Q := Nat.primeFactors_prod hQ
    rw [← hpf]
    exact Nat.squarefree_prod_primeFactors _
  · have hpf : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP
    rw [hpf]
    have hterm : ∀ p ∈ P, (∏ q ∈ P, q) / p = ∏ q ∈ P.erase p, q := by
      intro p hp
      have hpos : 0 < p := (hP p hp).pos
      have hmul : p * ∏ q ∈ P.erase p, q = ∏ q ∈ P, q :=
        Finset.mul_prod_erase P id hp
      rw [← hmul, Nat.mul_div_cancel_left _ hpos]
    calc (∑ p ∈ P, (∏ q ∈ P, q) / p)
        = ∑ p ∈ P, ∏ q ∈ P.erase p, q := Finset.sum_congr rfl hterm
      _ = ∏ q ∈ Q, q := hc1
  · have hpf : (∏ q ∈ Q, q).primeFactors = Q := Nat.primeFactors_prod hQ
    rw [hpf]
    have hterm : ∀ q ∈ Q, (∏ x ∈ Q, x) / q = ∏ x ∈ Q.erase q, x := by
      intro q hq
      have hpos : 0 < q := (hQ q hq).pos
      have hmul : q * ∏ x ∈ Q.erase q, x = ∏ x ∈ Q, x :=
        Finset.mul_prod_erase Q id hq
      rw [← hmul, Nat.mul_div_cancel_left _ hpos]
    calc (∑ q ∈ Q, (∏ x ∈ Q, x) / q)
        = ∑ q ∈ Q, ∏ x ∈ Q.erase q, x := Finset.sum_congr rfl hterm
      _ = ∏ p ∈ P, p := hc2
