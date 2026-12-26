import Mathlib

-- assembly for one_set_even_card_odd_part_bound

-- simp.AI include begin: one_set_window_parity sha256=58d41953d41996caf86f4fa6d7f8a5261edb49f5f05f48736261718d18d053f6
-- one_set_window_parity assembly

-- simp.AI include begin: one_set_general_sym_sum_dvd_v2 sha256=4a52b67c167f28ec2e070920eef703a1a4bf48850ff174bc9b27edd849958ae4
-- simp.AI include begin: one_set_general_sym_sum_dvd sha256=d666ec5b3a158dc72e5a3fcafcf08415ec94139c924f26e6fb64717462db8c18
-- simp.AI include begin: one_set_three_prime_other_sum_dvd sha256=a34b7a5b42388b884269314ca2c104ba585ce6434970d0c67134003905afebdc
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

theorem one_set_general_sym_sum_dvd_v2 (P Q : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hr : Nat.Prime r)
    (hrP : r ∈ P) (hrQ : r ∉ Q) (hmaxP : ∀ s ∈ P, s ≤ r) (hlt : ∀ q ∈ Q, q < r)
    (hQne : Q.Nonempty)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    r ∣ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x := by
  exact one_set_general_sym_sum_dvd P Q r hP hQ hr hrP hrQ hmaxP (fun s hs => hlt s hs) hprod
-- simp.AI include end: one_set_general_sym_sum_dvd_v2

-- simp.AI include begin: one_set_odd_sym_sum_parity sha256=e67bf33c021b043afc12370542f0118912a45ac8e2b4e93ec39c8b8503786e52
theorem odd_finset_prod (s : Finset ℕ) (h : ∀ x ∈ s, Odd x) : Odd (∏ x ∈ s, x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Odd.mul (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

theorem odd_finset_sum_iff (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, Odd (f x)) :
    (Odd (∑ x ∈ s, f x) ↔ Odd s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' : Odd (f a) := h a (Finset.mem_insert_self a s)
    have ih' : Odd (∑ x ∈ s, f x) ↔ Odd s.card :=
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hiff : Even (∑ x ∈ s, f x) ↔ Even s.card := by
      constructor
      · intro he
        rw [← Nat.not_odd_iff_even] at he ⊢
        exact fun ho => he (ih'.mpr ho)
      · intro he
        rw [← Nat.not_odd_iff_even] at he ⊢
        exact fun ho => he (ih'.mp ho)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.odd_add, Nat.odd_add_one, hiff]
    simp [ha']

theorem one_set_odd_sym_sum_parity (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (h2 : (2 : ℕ) ∉ Q) :
    (Odd (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) ↔ Odd Q.card) := by
  refine odd_finset_sum_iff Q (fun q => ∏ x ∈ Q.erase q, x) ?_
  intro q hq
  refine odd_finset_prod (Q.erase q) ?_
  intro x hx
  have hxQ : x ∈ Q := Finset.mem_of_mem_erase hx
  obtain hpx | hpx := (hQ x hxQ).eq_two_or_odd
  · exact absurd (hpx ▸ hxQ) h2
  · exact Nat.odd_iff.mpr hpx
-- simp.AI include end: one_set_odd_sym_sum_parity

-- simp.AI include begin: sym_sum_window_with_divisor sha256=f3bb7179de5776e4ba51158211ec74dcf3000a048fac8aca3a03463b254fa90a
-- sym_sum_window_with_divisor

-- simp.AI include begin: sym_sum_mul_least_le sha256=9cf44d4af495f2248384f7d2880d0f5a06eeea1a33af80f0be2de83154917274
theorem sym_sum_mul_least_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q) (qmin : ℕ)
    (hqmin : ∀ q ∈ Q, qmin ≤ q) :
    (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) * qmin ≤ Q.card * ∏ x ∈ Q, x := by
  have hq : ∀ q ∈ Q, (∏ x ∈ Q.erase q, x) * qmin ≤ ∏ x ∈ Q, x := by
    intro q hq
    have hprod : q * ∏ x ∈ Q.erase q, x = ∏ x ∈ Q, x := Finset.mul_prod_erase Q (fun x => x) hq
    calc (∏ x ∈ Q.erase q, x) * qmin ≤ (∏ x ∈ Q.erase q, x) * q :=
          Nat.mul_le_mul_left _ (hqmin q hq)
      _ = ∏ x ∈ Q, x := by rw [mul_comm]; exact hprod
  rw [Finset.sum_mul]
  calc ∑ q ∈ Q, (∏ x ∈ Q.erase q, x) * qmin ≤ ∑ q ∈ Q, ∏ x ∈ Q, x := Finset.sum_le_sum hq
    _ = Q.card * ∏ x ∈ Q, x := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp
-- simp.AI include end: sym_sum_mul_least_le

theorem sym_sum_window_with_divisor (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hne : Q.Nonempty) (qmin r : ℕ) (hqmin : ∀ q ∈ Q, qmin ≤ q) (hr : 1 ≤ r)
    (hdiv : r ∣ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x) :
    r * qmin ≤ Q.card * ∏ x ∈ Q, x := by
  have hpos : 0 < ∑ q ∈ Q, ∏ x ∈ Q.erase q, x := by
    obtain ⟨q0, hq0⟩ := hne
    have hterm : 0 < ∏ x ∈ Q.erase q0, x :=
      Finset.prod_pos (fun x hx => (hQ x (Finset.mem_of_mem_erase hx)).pos)
    have hle0 : ∏ x ∈ Q.erase q0, x ≤ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x :=
      Finset.single_le_sum (f := fun q => ∏ x ∈ Q.erase q, x) (fun q _ => Nat.zero_le _) hq0
    omega
  have hle : r ≤ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x := Nat.le_of_dvd hpos hdiv
  calc r * qmin ≤ (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) * qmin := Nat.mul_le_mul_right _ hle
    _ ≤ Q.card * ∏ x ∈ Q, x := sym_sum_mul_least_le Q hQ qmin hqmin
-- simp.AI include end: sym_sum_window_with_divisor

theorem one_set_window_parity (P Q : Finset ℕ) (r : ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ q ∈ Q, Nat.Prime q) (hr : Nat.Prime r) (hrP : r ∈ P) (hrQ : r ∉ Q)
    (hmaxP : ∀ s ∈ P, s ≤ r) (hlt : ∀ q ∈ Q, q < r) (hQne : Q.Nonempty)
    (h2 : (2 : ℕ) ∉ Q)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    r ∣ (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) ∧
      (Odd (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) ↔ Odd Q.card) ∧
      r * 2 ≤ (Q.card : ℕ) * ∏ x ∈ Q, x := by
  have hdiv : r ∣ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x :=
    one_set_general_sym_sum_dvd_v2 P Q r hP hQ hr hrP hrQ hmaxP hlt hQne hprod
  have hpar : Odd (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) ↔ Odd Q.card :=
    one_set_odd_sym_sum_parity Q hQ h2
  have hq2 : ∀ q ∈ Q, 2 ≤ q := by
    intro q hq
    have hp : Nat.Prime q := hQ q hq
    have hne : q ≠ 2 := by
      intro h; exact h2 (h ▸ hq)
    have := hp.two_le
    omega
  have hwin : r * 2 ≤ (Q.card : ℕ) * ∏ x ∈ Q, x :=
    sym_sum_window_with_divisor Q hQ hQne 2 r hq2 hr.one_le hdiv
  exact ⟨hdiv, hpar, hwin⟩
-- simp.AI include end: one_set_window_parity

-- simp.AI include begin: one_set_even_card_double_divisor sha256=4341f9f047f132a38f9c6faabc74010ede9477ce7c04383316ba114eba81fa67
-- assembly for one_set_even_card_double_divisor

-- simp.AI include begin: one_set_window_parity sha256=58d41953d41996caf86f4fa6d7f8a5261edb49f5f05f48736261718d18d053f6
-- one_set_window_parity assembly

-- simp.AI include begin: one_set_general_sym_sum_dvd_v2 sha256=4a52b67c167f28ec2e070920eef703a1a4bf48850ff174bc9b27edd849958ae4
-- simp.AI include begin: one_set_general_sym_sum_dvd sha256=d666ec5b3a158dc72e5a3fcafcf08415ec94139c924f26e6fb64717462db8c18
-- simp.AI include begin: one_set_three_prime_other_sum_dvd sha256=a34b7a5b42388b884269314ca2c104ba585ce6434970d0c67134003905afebdc
-- simp.AI include begin: recip_sum_denom_p_adic sha256=15ab0c18671365ebbfb52f34f2891e7572b4ae1c069ebc3c723e70bc6412143d
-- recip_sum_denom_p_adic: reduced denominator divisible by the maximal prime r, numerator coprime to r.

-- simp.AI include begin: not_dvd_sum_erase_prod sha256=190f09ebd4eadb423291198d9b40c10908f259999d67bcd8ac7360b44340ae5c
theorem one_set_even_card_double_divisor (P Q : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hr : Nat.Prime r)
    (hrP : r ∈ P) (hrQ : r ∉ Q) (hmaxP : ∀ s ∈ P, s ≤ r) (hlt : ∀ q ∈ Q, q < r)
    (hQne : Q.Nonempty) (h2 : (2 : ℕ) ∉ Q)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (heven : Q.card % 2 = 0) :
    (2 * r) ∣ (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) := by
  obtain ⟨hdiv, hpar, -⟩ :=
    one_set_window_parity P Q r hP hQ hr hrP hrQ hmaxP hlt hQne h2 hprod
  have hrne2 : r ≠ 2 := by
    obtain ⟨q, hq⟩ := hQne
    have hq' := hlt q hq
    have hq2 := (hQ q hq).two_le
    omega
  have hrodd : Odd r := by
    rcases hr.eq_two_or_odd with h | h
    · exact absurd h hrne2
    · exact Nat.odd_iff.mpr h
  have hcardnotodd : ¬ Odd Q.card := by
    intro h
    rw [Nat.odd_iff] at h
    omega
  have hnote : ¬ Odd (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) := fun h => hcardnotodd (hpar.mp h)
  have h2e : 2 ∣ ∑ q ∈ Q, ∏ x ∈ Q.erase q, x := by
    have := Nat.not_odd_iff_even.mp hnote
    exact even_iff_two_dvd.mp this
  obtain ⟨k, hk⟩ := hdiv
  have hcop : Nat.Coprime 2 r := Nat.coprime_two_left.mpr hrodd
  have h2k : 2 ∣ k := by
    have h2e' : 2 ∣ r * k := by rw [← hk]; exact h2e
    exact hcop.dvd_of_dvd_mul_left h2e'
  obtain ⟨m, hm⟩ := h2k
  exact ⟨m, by rw [hk, hm]; ring⟩
-- simp.AI include end: one_set_even_card_double_divisor

theorem one_set_even_card_odd_part_bound (P Q : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hr : Nat.Prime r)
    (hrP : r ∈ P) (hrQ : r ∉ Q) (hmaxP : ∀ s ∈ P, s ≤ r) (hlt : ∀ q ∈ Q, q < r)
    (hQne : Q.Nonempty) (h2 : (2 : ℕ) ∉ Q)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (heven : Q.card % 2 = 0) :
    r * 2 ≤ (Q.card : ℕ) * ∏ x ∈ Q, x ∧
      (2 * r) ∣ (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) ∧
      2 * r ≤ (Q.card : ℕ) * ∏ x ∈ Q, x := by
  obtain ⟨-, -, hwin⟩ :=
    one_set_window_parity P Q r hP hQ hr hrP hrQ hmaxP hlt hQne h2 hprod
  have hdiv2 : (2 * r) ∣ (∑ q ∈ Q, ∏ x ∈ Q.erase q, x) :=
    one_set_even_card_double_divisor P Q r hP hQ hr hrP hrQ hmaxP hlt hQne h2 hprod heven
  have hq2 : ∀ q ∈ Q, 2 ≤ q := fun q hq => (hQ q hq).two_le
  have hwin2 : 2 * r * 2 ≤ (Q.card : ℕ) * ∏ x ∈ Q, x :=
    sym_sum_window_with_divisor Q hQ hQne 2 (2 * r) hq2
      (by have := hr.two_le; omega) hdiv2
  exact ⟨hwin, hdiv2, by omega⟩
