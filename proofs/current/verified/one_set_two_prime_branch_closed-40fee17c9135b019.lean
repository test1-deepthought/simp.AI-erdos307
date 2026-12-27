import Mathlib

-- one_set_two_prime_branch_closed: closes the |Q| = 2 stratum of the one-set branch

-- simp.AI include begin: one_set_two_prime_other_has_two sha256=c4b3453ff641e3acf0d6fde7cbe399ceca2590d4b26fe2ad226b08ed3fd6a6a4
-- simp.AI include begin: one_set_two_prime_other_sum sha256=fddbfb7e474e018e18c9ba14fd43c16c76b59c35db180c6739d0dfee7bd1bc5b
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

theorem one_set_two_prime_other_sum (P Q : Finset ℕ) (r q1 q2 : ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hr : Nat.Prime r) (hrP : r ∈ P) (hmaxP : ∀ s ∈ P, s ≤ r)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne12 : q1 ≠ q2) (hQeq : Q = {q1, q2})
    (hlt : ∀ s ∈ Q, s < r)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ x ∈ Q, (x : ℚ)⁻¹) = 1) : r = q1 + q2 := by
  obtain ⟨a, b, hab, hrepP, hrb, hra⟩ := recip_sum_denom_p_adic P r hP hrP hmaxP
  have hb : b ≠ 0 := by
    rintro rfl
    have hpos : (0 : ℚ) < ∑ p ∈ P, (p : ℚ)⁻¹ := by
      refine Finset.sum_pos (fun p hp => ?_) ⟨r, hrP⟩
      exact inv_pos.mpr (by exact_mod_cast (hP p hp).pos)
    rw [hrepP] at hpos
    simp at hpos
  have h1 : (q1 : ℚ) ≠ 0 := by exact_mod_cast hq1.ne_zero
  have h2 : (q2 : ℚ) ≠ 0 := by exact_mod_cast hq2.ne_zero
  have hSQ : (∑ x ∈ Q, (x : ℚ)⁻¹) = ((q1 : ℚ) + q2) / ((q1 : ℚ) * q2) := by
    rw [hQeq, Finset.sum_pair hne12]
    field_simp
    ring
  have hmul : ((a : ℚ) / b) * (((q1 : ℚ) + q2) / ((q1 : ℚ) * q2)) = 1 := by
    rw [← hrepP, ← hSQ]; exact hprod
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hnatq : ((a * (q1 + q2) : ℕ) : ℚ) = ((b * (q1 * q2) : ℕ) : ℚ) := by
    have h3 := hmul
    field_simp at h3
    push_cast
    linarith [h3]
  have hnat : a * (q1 + q2) = b * (q1 * q2) := by exact_mod_cast hnatq
  have hq1lt : q1 < r := hlt q1 (by rw [hQeq]; simp)
  have hq2lt : q2 < r := hlt q2 (by rw [hQeq]; simp)
  have hrd : ¬ r ∣ q1 * q2 := by
    intro hdvd
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h | h
    · have := Nat.le_of_dvd hq1.pos h; omega
    · have := Nat.le_of_dvd hq2.pos h; omega
  have hcop_ra : Nat.Coprime r a := by
    have hdiv : Nat.gcd r a ∣ r := Nat.gcd_dvd_left r a
    rcases (Nat.dvd_prime hr).1 hdiv with hh | hh
    · exact hh
    · exact absurd (hh ▸ Nat.gcd_dvd_right r a) hra
  have hAc : r ∣ a * (q1 + q2) := by
    rw [hnat]; exact dvd_mul_of_dvd_left hrb _
  have hrc : r ∣ q1 + q2 := hcop_ra.dvd_of_dvd_mul_left hAc
  obtain ⟨k, hk⟩ := hrc
  have hkpos : k ≠ 0 := by
    rintro rfl
    have := hq1.two_le
    have := hq2.two_le
    omega
  have hlt2 : q1 + q2 < 2 * r := by omega
  have hklt : k < 2 := by
    have : r * k < r * 2 := by rw [← hk]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hk1 : k = 1 := by omega
  rw [hk, hk1, mul_one]
-- simp.AI include end: one_set_two_prime_other_sum

theorem one_set_two_prime_other_has_two (P Q : Finset ℕ) (r q1 q2 : ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hr : Nat.Prime r) (hrP : r ∈ P) (hmaxP : ∀ s ∈ P, s ≤ r)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne12 : q1 ≠ q2) (hQeq : Q = {q1, q2})
    (hlt : ∀ s ∈ Q, s < r)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ x ∈ Q, (x : ℚ)⁻¹) = 1) : (2 : ℕ) ∈ Q := by
  have hsum : r = q1 + q2 :=
    one_set_two_prime_other_sum P Q r q1 q2 hP hr hrP hmaxP hq1 hq2 hne12 hQeq hlt hprod
  have h2 : q1 = 2 ∨ q2 = 2 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    have ho1 : Odd q1 := by
      rcases hq1.eq_two_or_odd with hh | hh
      · exact absurd hh h1
      · exact Nat.odd_iff.mpr hh
    have ho2 : Odd q2 := by
      rcases hq2.eq_two_or_odd with hh | hh
      · exact absurd hh h2
      · exact Nat.odd_iff.mpr hh
    obtain ⟨a, ha⟩ := ho1
    obtain ⟨b, hb⟩ := ho2
    have hdvd : 2 ∣ r := by rw [hsum]; omega
    rcases (Nat.dvd_prime hr).1 hdvd with hh | hh
    · omega
    · have := hq1.two_le
      have := hq2.two_le
      omega
  rcases h2 with h | h
  · rw [hQeq, h]; simp
  · rw [hQeq, h]; simp
-- simp.AI include end: one_set_two_prime_other_has_two

-- simp.AI include begin: one_set_two_prime_other_sum sha256=fddbfb7e474e018e18c9ba14fd43c16c76b59c35db180c6739d0dfee7bd1bc5b
-- simp.AI include begin: recip_sum_denom_p_adic sha256=15ab0c18671365ebbfb52f34f2891e7572b4ae1c069ebc3c723e70bc6412143d
-- recip_sum_denom_p_adic: reduced denominator divisible by the maximal prime r, numerator coprime to r.

-- simp.AI include begin: not_dvd_sum_erase_prod sha256=190f09ebd4eadb423291198d9b40c10908f259999d67bcd8ac7360b44340ae5c
-- simp.AI include end: one_set_two_prime_other_sum

theorem one_set_two_prime_branch_closed (P Q : Finset ℕ) (r : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hr : Nat.Prime r) (hrP : r ∈ P) (hrQ : r ∉ Q)
    (hmaxP : ∀ s ∈ P, s ≤ r) (hmaxQ : ∀ s ∈ Q, s ≤ r)
    (hcardQ : Q.card = 2)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) : False := by
  obtain ⟨q1, q2, hne, hQeq⟩ := Finset.card_eq_two.mp hcardQ
  have hq1 : Nat.Prime q1 := hQ q1 (by rw [hQeq]; simp)
  have hq2 : Nat.Prime q2 := hQ q2 (by rw [hQeq]; simp)
  have hlt : ∀ s ∈ Q, s < r := by
    intro s hs
    have hle := hmaxQ s hs
    have hne' : s ≠ r := fun h => hrQ (h ▸ hs)
    omega
  have h2Q : (2 : ℕ) ∈ Q :=
    one_set_two_prime_other_has_two P Q r q1 q2 hP hr hrP hmaxP hq1 hq2 hne hQeq hlt hprod
  obtain ⟨q, hQ2, hne2⟩ : ∃ q : ℕ, Q = {2, q} ∧ (2 : ℕ) ≠ q := by
    rw [hQeq] at h2Q
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2Q
    rcases h2Q with h2 | h2
    · exact ⟨q2, by rw [hQeq, ← h2], fun hc => hne (h2.symm.trans hc)⟩
    · exact ⟨q1, by rw [hQeq, ← h2]; exact Finset.pair_comm q1 2, fun hc => hne (hc.symm.trans h2)⟩
  have hqprime : Nat.Prime q := hQ q (by rw [hQ2]; simp)
  have hqr : r = 2 + q :=
    one_set_two_prime_other_sum P Q r 2 q hP hr hrP hmaxP Nat.prime_two hqprime hne2 hQ2 hlt hprod
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hqprime.pos
  have hQsum : (∑ x ∈ Q, (x : ℚ)⁻¹) = 1/2 + (q : ℚ)⁻¹ := by
    rw [hQ2, Finset.sum_insert (by simp [hne2]), Finset.sum_singleton]
    norm_num
  have hmain : (∑ p ∈ P, (p : ℚ)⁻¹) * ((q : ℚ) + 2) = 2 * (q : ℚ) := by
    have hp2 := hprod
    rw [hQsum] at hp2
    have hq0 : (q : ℚ) ≠ 0 := by positivity
    field_simp at hp2
    simpa [one_div] using hp2
  have hsplit : (∑ p ∈ P, (p : ℚ)⁻¹) = (r : ℚ)⁻¹ + ∑ p ∈ P.erase r, (p : ℚ)⁻¹ :=
    (Finset.add_sum_erase P (fun p : ℕ => (p : ℚ)⁻¹) hrP).symm
  have hrq : (r : ℚ) = (q : ℚ) + 2 := by
    rw [hqr]; push_cast; ring
  have hSsplit : (∑ p ∈ P.erase r, (p : ℚ)⁻¹) * ((q : ℚ) + 2) = 2 * (q : ℚ) - 1 := by
    have hsub : (∑ p ∈ P.erase r, (p : ℚ)⁻¹) = (∑ p ∈ P, (p : ℚ)⁻¹) - (r : ℚ)⁻¹ := by
      rw [hsplit]; ring
    have hexp : (∑ p ∈ P.erase r, (p : ℚ)⁻¹) * ((q : ℚ) + 2)
        = (∑ p ∈ P, (p : ℚ)⁻¹) * ((q : ℚ) + 2) - (r : ℚ)⁻¹ * ((q : ℚ) + 2) := by
      rw [hsub]; ring
    rw [hexp, hmain, hrq]
    have hq02 : ((q : ℚ) + 2) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hq02]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∏ p ∈ P.erase r, p := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hN]
    exact Finset.prod_pos (fun p hp => (hP p (Finset.mem_of_mem_erase hp)).pos)
  have hNne : (N : ℚ) ≠ 0 := by
    have hpos' : (0:ℕ) < N := hNpos
    exact_mod_cast hpos'.ne'
  have hmult : (∑ p ∈ P.erase r, (N : ℚ) / (p : ℚ))
      = (∑ p ∈ P.erase r, (p : ℚ)⁻¹) * (N : ℚ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hp0 : (p : ℚ) ≠ 0 := by
      have h := (hP p (Finset.mem_of_mem_erase hp)).ne_zero
      exact_mod_cast h
    field_simp
  have hEq : (∑ p ∈ P.erase r, (N : ℚ) / (p : ℚ)) * ((q : ℚ) + 2)
      = (2 * (q : ℚ) - 1) * (N : ℚ) := by
    rw [hmult]
    calc (∑ p ∈ P.erase r, (p : ℚ)⁻¹) * (N : ℚ) * ((q : ℚ) + 2)
        = ((∑ p ∈ P.erase r, (p : ℚ)⁻¹) * ((q : ℚ) + 2)) * (N : ℚ) := by ring
      _ = (2 * (q : ℚ) - 1) * (N : ℚ) := by rw [hSsplit]
  have hcast : ((∑ p ∈ P.erase r, N / p : ℕ) : ℚ)
      = ∑ p ∈ P.erase r, (N : ℚ) / (p : ℚ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro p hp
    have hpdiv : p ∣ N := by
      rw [hN]
      exact Finset.dvd_prod_of_mem (fun x : ℕ => x) hp
    have hp0 : (p : ℚ) ≠ 0 := by
      have h := (hP p (Finset.mem_of_mem_erase hp)).ne_zero
      exact_mod_cast h
    have hmul : ((N / p : ℕ) : ℚ) * (p : ℚ) = (N : ℚ) := by
      have h := Nat.div_mul_cancel hpdiv
      have h' : ((N / p * p : ℕ) : ℚ) = (N : ℚ) := by rw [h]
      push_cast at h'
      exact h'
    exact (eq_div_iff hp0).mpr hmul
  have hsubcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
    have h1 : 1 ≤ 2 * q := by
      have := hqprime.two_le
      omega
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hNat : (∑ p ∈ P.erase r, N / p) * (q + 2) = (2 * q - 1) * N := by
    have h1 := hEq
    rw [← hcast, ← hsubcast] at h1
    push_cast at h1
    exact_mod_cast h1
  have hqr2 : q + 2 = r := by omega
  have hdiv : r ∣ (2 * q - 1) * N := by
    rw [← hqr2]
    exact ⟨∑ p ∈ P.erase r, N / p, by rw [← hNat]; ring⟩
  have key : ∀ s : Finset ℕ, (∀ x ∈ s, Nat.Prime x) → r ∣ ∏ x ∈ s, x → ∃ x ∈ s, x = r := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _ hd
        simp only [Finset.prod_empty] at hd
        exact absurd (Nat.dvd_one.mp hd) hr.ne_one
    | insert a s ha ih =>
        intro hs hd
        rw [Finset.prod_insert ha] at hd
        rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
        · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
          exact ((Nat.prime_dvd_prime_iff_eq hr (hs a (Finset.mem_insert_self a s))).mp h).symm
        · obtain ⟨x, hx, hxr⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy)) h
          exact ⟨x, Finset.mem_insert_of_mem hx, hxr⟩
  have hrN : ¬ r ∣ N := by
    intro hd
    rw [hN] at hd
    obtain ⟨x, hx, hxr⟩ := key (P.erase r) (fun y hy => hP y (Finset.mem_of_mem_erase hy)) hd
    exact Finset.ne_of_mem_erase hx hxr
  have h2q1 : r ∣ 2 * q - 1 := by
    rcases hr.dvd_mul.mp hdiv with h | h
    · exact h
    · exact absurd h hrN
  have hr5 : r = 5 := by
    have h5 : r ∣ 5 := by
      have h2 : r ∣ 2 * r := ⟨2, by ring⟩
      have hsub : r ∣ 2 * r - (2 * q - 1) := Nat.dvd_sub h2 h2q1
      have heq : 2 * r - (2 * q - 1) = 5 := by
        have hA : 2 * r = 2 * q + 4 := by rw [hqr]; ring
        have hB : 1 ≤ 2 * q := by
          have := hqprime.two_le
          omega
        omega
      rwa [heq] at hsub
    rcases (Nat.dvd_prime Nat.prime_five).mp h5 with h | h
    · rw [h] at hr; exact absurd hr (by norm_num)
    · exact h
  have hq3 : q = 3 := by omega
  have hPsub : P ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    have hpprime : Nat.Prime p := hP p hp
    have hle : p ≤ 5 := by
      have h := hmaxP p hp
      omega
    have h2' := hpprime.two_le
    have hp4 : p ≠ 4 := by
      intro h; rw [h] at hpprime; norm_num [Nat.Prime] at hpprime
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases p
    · simp
    · simp
    · exact absurd rfl hp4
    · simp
  have hSle : (∑ p ∈ P, (p : ℚ)⁻¹) ≤ ∑ p ∈ ({2, 3, 5} : Finset ℕ), (p : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun x _ _ => by positivity)
  have hval : (∑ p ∈ ({2, 3, 5} : Finset ℕ), (p : ℚ)⁻¹) = 31/30 := by
    have h1 : ({2, 3, 5} : Finset ℕ) = insert 2 (insert 3 ({5} : Finset ℕ)) := rfl
    rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  have hSval : (∑ p ∈ P, (p : ℚ)⁻¹) = 2 * (q : ℚ) / ((q : ℚ) + 2) := by
    have hq02 : ((q : ℚ) + 2) ≠ 0 := by positivity
    rw [eq_div_iff hq02]
    exact hmain
  have hS3 : (∑ p ∈ P, (p : ℚ)⁻¹) = (6/5 : ℚ) := by
    rw [hSval, hq3]
    norm_num
  rw [hS3, hval] at hSle
  norm_num at hSle
