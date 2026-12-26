
theorem witness_swap_quadratic (P Q : Finset ℕ) (r : ℕ)
    (hQ0 : 0 < ∑ q ∈ Q, (q : ℚ)⁻¹) (hr : (0 : ℚ) < (r : ℚ))
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hswap : (∑ p ∈ P, (p : ℚ)⁻¹ - 1 / (r : ℚ)) * (∑ q ∈ Q, (q : ℚ)⁻¹ + 1 / 2) = 1) :
    (r : ℚ) * (∑ p ∈ P, (p : ℚ)⁻¹) ^ 2 - (∑ p ∈ P, (p : ℚ)⁻¹) - 2 = 0 := by
  set A := ∑ p ∈ P, (p : ℚ)⁻¹
  set B := ∑ q ∈ Q, (q : ℚ)⁻¹
  have hA0 : A ≠ 0 := by
    intro h
    rw [h] at hprod
    simp at hprod
  have hB : B = 1 / A := by
    field_simp
    linarith [hprod]
  rw [hB] at hswap
  have hr0 : (r : ℚ) ≠ 0 := ne_of_gt hr
  field_simp at hswap
  field_simp
  nlinarith [hswap]

theorem witness_swap_disc_square (P Q : Finset ℕ) (r : ℕ)
    (hQ0 : 0 < ∑ q ∈ Q, (q : ℚ)⁻¹) (hr : (0 : ℚ) < (r : ℚ))
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hswap : (∑ p ∈ P, (p : ℚ)⁻¹ - 1 / (r : ℚ)) * (∑ q ∈ Q, (q : ℚ)⁻¹ + 1 / 2) = 1) :
    ∃ m : ℕ, 1 + 8 * r = m ^ 2 := by
  have hq := witness_swap_quadratic P Q r hQ0 hr hprod hswap
  have hx : (2 * (r : ℚ) * (∑ p ∈ P, (p : ℚ)⁻¹) - 1) ^ 2 = ((1 + 8 * r : ℕ) : ℚ) := by
    push_cast
    nlinarith [hq]
  have hsq : IsSquare (((1 + 8 * r : ℕ)) : ℚ) := by
    rw [isSquare_iff_exists_sq]
    exact ⟨_, hx.symm⟩
  have hsqN : IsSquare (1 + 8 * r) := Rat.isSquare_natCast_iff.mp hsq
  obtain ⟨m, hm⟩ := (isSquare_iff_exists_sq (1 + 8 * r)).1 hsqN
  exact ⟨m, hm⟩

theorem eight_mul_prime_add_one_square (r m : ℕ) (hr : Nat.Prime r) (hm : 1 + 8 * r = m ^ 2) : r = 3 := by
  have hr2 : 2 ≤ r := hr.two_le
  have hm2 : m ^ 2 = 8 * r + 1 := by omega
  have hodd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · exfalso
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
      have h4 : 4 ∣ m ^ 2 := by
        refine ⟨t ^ 2, ?_⟩
        rw [ht]; ring
      rw [hm2] at h4
      obtain ⟨u, hu⟩ := h4
      omega
    · exact h
  obtain ⟨j, hj⟩ : ∃ j, m = 2 * j + 1 := by
    refine ⟨(m - 1) / 2, by omega⟩
  have hj2 : 2 * r = j * j + j := by
    have hsq : (2 * j + 1) ^ 2 = 4 * (j * j) + 4 * j + 1 := by ring
    rw [hj, hsq] at hm2
    omega
  have hcomp : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a * b = r → False := by
    intro a b ha hb hab
    have ha_lt : a < r := by
      have h1 : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
      have h2 : a * 2 = 2 * a := mul_comm a 2
      omega
    have hb_lt : b < r := by
      have h1 : b * 2 ≤ b * a := Nat.mul_le_mul_left b ha
      have h2 : b * a = a * b := mul_comm b a
      omega
    have hdvd : r ∣ a * b := by rw [hab]
    rcases hr.dvd_mul.mp hdvd with h | h
    · have := Nat.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (by omega) h; omega
  rcases Nat.lt_or_ge j 3 with hlt | hge
  · interval_cases j <;> omega
  · rcases Nat.even_or_odd j with hev | hodd2
    · obtain ⟨t, ht⟩ := hev
      have ht2 : 2 ≤ t := by omega
      have hj2' : 2 * r = (t + t) * (t + t) + (t + t) := by
        rw [← ht]; exact hj2
      have hexp : (t + t) * (t + t) + (t + t) = 2 * (t * (2 * t + 1)) := by ring
      have hreq : t * (2 * t + 1) = r := by omega
      exact (hcomp t (2 * t + 1) (by omega) (by omega) hreq).elim
    · obtain ⟨t, ht⟩ := hodd2
      have ht1 : 1 ≤ t := by omega
      have hj2' : 2 * r = (2 * t + 1) * (2 * t + 1) + (2 * t + 1) := by
        rw [← ht]; exact hj2
      have hexp : (2 * t + 1) * (2 * t + 1) + (2 * t + 1) = 2 * ((2 * t + 1) * (t + 1)) := by ring
      have hreq : (2 * t + 1) * (t + 1) = r := by omega
      exact (hcomp (2 * t + 1) (t + 1) (by omega) (by omega) hreq).elim

theorem witness_swap_r_eq_three (P Q : Finset ℕ) (r : ℕ) (hr : Nat.Prime r)
    (hQ0 : 0 < ∑ q ∈ Q, (q : ℚ)⁻¹) (hrpos : (0 : ℚ) < (r : ℚ))
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hswap : (∑ p ∈ P, (p : ℚ)⁻¹ - 1 / (r : ℚ)) * (∑ q ∈ Q, (q : ℚ)⁻¹ + 1 / 2) = 1) :
    r = 3 := by
  obtain ⟨m, hm⟩ := witness_swap_disc_square P Q r hQ0 hrpos hprod hswap
  exact eight_mul_prime_add_one_square r m hr hm

theorem no_swap_witness (P Q : Finset ℕ) (r : ℕ) (hr : Nat.Prime r)
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hrP : r ∈ P)
    (hmax : ∀ s, s ∈ P ∨ s ∈ Q → s ≤ r) (hQ0 : 0 < ∑ q ∈ Q, (q : ℚ)⁻¹)
    (hprod : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    (∑ p ∈ P, (p : ℚ)⁻¹ - 1 / (r : ℚ)) * (∑ q ∈ Q, (q : ℚ)⁻¹ + 1 / 2) ≠ 1 := by
  intro hswap
  have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr.pos
  have h3 : r = 3 := witness_swap_r_eq_three P Q r hr hQ0 hrpos hprod hswap
  have hPsub : ∀ p ∈ P, p = 2 ∨ p = 3 := by
    intro p hp
    have hle := hmax p (Or.inl hp)
    have hp2 := (hP p hp).two_le
    omega
  have hQsub : ∀ q ∈ Q, q = 2 ∨ q = 3 := by
    intro q hq
    have hle := hmax q (Or.inr hq)
    have hq2 := (hQ q hq).two_le
    omega
  have hPS : ∑ p ∈ P, (p : ℚ)⁻¹ ≤ 1 / 2 + 1 / 3 := by
    have hsub : P ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      rcases hPsub p hp with h | h <;> simp [h]
    calc ∑ p ∈ P, (p : ℚ)⁻¹ ≤ ∑ p ∈ ({2, 3} : Finset ℕ), (p : ℚ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 / 2 + 1 / 3 := by norm_num
  have hQS : ∑ q ∈ Q, (q : ℚ)⁻¹ ≤ 1 / 2 + 1 / 3 := by
    have hsub : Q ⊆ ({2, 3} : Finset ℕ) := by
      intro q hq
      rcases hQsub q hq with h | h <;> simp [h]
    calc ∑ q ∈ Q, (q : ℚ)⁻¹ ≤ ∑ q ∈ ({2, 3} : Finset ℕ), (q : ℚ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 / 2 + 1 / 3 := by norm_num
  by_cases h3Q : (3 : ℕ) ∈ Q
  · have h1 : ∑ p ∈ P, (p : ℚ)⁻¹ ≤ 5 / 6 := by linarith
    have h2 : ∑ q ∈ Q, (q : ℚ)⁻¹ ≤ 5 / 6 := by linarith
    have hp1 : (0 : ℚ) ≤ ∑ p ∈ P, (p : ℚ)⁻¹ := by positivity
    have hp2 : (0 : ℚ) ≤ ∑ q ∈ Q, (q : ℚ)⁻¹ := by positivity
    have hle : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≤ 5 / 6 * (5 / 6) :=
      mul_le_mul h1 h2 hp2 (by norm_num)
    linarith
  · have hsub2 : Q ⊆ ({2} : Finset ℕ) := by
      intro q hq
      rcases hQsub q hq with h | h
      · simp [h]
      · exact absurd (h ▸ hq) h3Q
    have hQne : Q.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h] at hQ0
      simp at hQ0
    have hmem2 : (2 : ℕ) ∈ Q := by
      obtain ⟨q, hq⟩ := hQne
      rcases hQsub q hq with h | h
      · rwa [h] at hq
      · exact absurd (h ▸ hq) h3Q
    have hQeq : Q = {2} := Finset.Subset.antisymm hsub2 (Finset.singleton_subset_iff.mpr hmem2)
    have hQval : (∑ q ∈ Q, (q : ℚ)⁻¹) = 1 / 2 := by
      rw [hQeq]; norm_num
    rw [hQval] at hprod
    have hSP : (∑ p ∈ P, (p : ℚ)⁻¹) = 2 := by linarith
    linarith
