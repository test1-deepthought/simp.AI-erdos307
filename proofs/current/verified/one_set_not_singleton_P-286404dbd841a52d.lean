theorem one_set_not_singleton_P (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ q ∈ Q, Nat.Prime q) (r : ℕ) (hrP : r ∈ P) (hrQ : r ∉ Q)
    (hPsing : ∀ p ∈ P, p = r) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) ≠ 1 := by
  classical
  have hrprime : Nat.Prime r := hP r hrP
  have hSP : (∑ p ∈ P, (p : ℚ)⁻¹) = (r : ℚ)⁻¹ := by
    have hPeq : P = {r} := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_singleton.mpr (hPsing x hx)
      · intro hx
        rw [Finset.mem_singleton] at hx
        rw [hx]
        exact hrP
    rw [hPeq, Finset.sum_singleton]
  intro hprod
  have hSQ : (∑ q ∈ Q, (q : ℚ)⁻¹) = (r : ℚ) := by
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hrprime.ne_zero
    rw [hSP] at hprod
    have h1 : (r : ℚ) * ((r : ℚ)⁻¹ * (∑ q ∈ Q, (q : ℚ)⁻¹)) = (r : ℚ) := by
      rw [hprod, mul_one]
    rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul] at h1
    exact h1
  have hQne : Q.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hSQ
    simp only [Finset.sum_empty] at hSQ
    have hzero : r = 0 := by exact_mod_cast hSQ.symm
    exact hrprime.ne_zero hzero
  have hcommon : (∑ q ∈ Q, (q : ℚ)⁻¹)
      = (((∑ q ∈ Q, ∏ y ∈ Q.erase q, y : ℕ)) : ℚ) / ((∏ y ∈ Q, y : ℕ) : ℚ) := by
    have hDne : (((∏ y ∈ Q, y : ℕ)) : ℚ) ≠ 0 := by
      have hpos : 0 < (∏ y ∈ Q, y : ℕ) := Finset.prod_pos (fun y hy => (hQ y hy).pos)
      exact_mod_cast hpos.ne'
    have hterm : ∀ q ∈ Q, (q : ℚ)⁻¹
        = (((∏ y ∈ Q.erase q, y : ℕ)) : ℚ) / (((∏ y ∈ Q, y : ℕ)) : ℚ) := by
      intro q hq
      have hmul : q * ∏ y ∈ Q.erase q, y = ∏ y ∈ Q, y := Finset.mul_prod_erase Q id hq
      have hcast : (q : ℚ) * (((∏ y ∈ Q.erase q, y : ℕ)) : ℚ)
          = (((∏ y ∈ Q, y : ℕ)) : ℚ) := by
        rw [← Nat.cast_mul, hmul]
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hQ q hq).ne_zero
      rw [eq_div_iff hDne, ← hcast, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    simp only [Nat.cast_sum]
  have hND : (∑ q ∈ Q, ∏ y ∈ Q.erase q, y : ℕ) = r * (∏ y ∈ Q, y : ℕ) := by
    have hDne : (((∏ y ∈ Q, y : ℕ)) : ℚ) ≠ 0 := by
      have hpos : 0 < (∏ y ∈ Q, y : ℕ) := Finset.prod_pos (fun y hy => (hQ y hy).pos)
      exact_mod_cast hpos.ne'
    have hEq : (((∑ q ∈ Q, ∏ y ∈ Q.erase q, y : ℕ)) : ℚ)
        = (r : ℚ) * (((∏ y ∈ Q, y : ℕ)) : ℚ) := by
      have h1 : (((∑ q ∈ Q, ∏ y ∈ Q.erase q, y : ℕ)) : ℚ) / (((∏ y ∈ Q, y : ℕ)) : ℚ)
          = (r : ℚ) := by rw [← hcommon]; exact hSQ
      rw [div_eq_iff hDne] at h1
      exact h1
    have hEq' : (((∑ q ∈ Q, ∏ y ∈ Q.erase q, y : ℕ)) : ℚ)
        = ((r * (∏ y ∈ Q, y : ℕ) : ℕ) : ℚ) := by
      rw [Nat.cast_mul]
      exact hEq
    exact_mod_cast hEq'
  obtain ⟨q, hqQ⟩ := hQne
  have hqprime : Nat.Prime q := hQ q hqQ
  have hndvd_prod : ∀ (S : Finset ℕ), (∀ y ∈ S, ¬ q ∣ y) → ¬ q ∣ ∏ y ∈ S, y := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        simp only [Finset.prod_empty]
        intro h
        exact hqprime.ne_one (Nat.dvd_one.mp h)
    | insert a S ha ih =>
        intro hy h
        rw [Finset.prod_insert ha] at h
        rcases (Nat.Prime.dvd_mul hqprime).mp h with h1 | h2
        · exact hy a (Finset.mem_insert_self a S) h1
        · exact ih (fun y hy' => hy y (Finset.mem_insert_of_mem hy')) h2
  have hErase : ¬ q ∣ ∏ y ∈ Q.erase q, y := by
    apply hndvd_prod
    intro y hy hdq
    obtain ⟨hyq, hyQ⟩ := Finset.mem_erase.mp hy
    rcases (Nat.dvd_prime (hQ y hyQ)).mp hdq with h1 | h2
    · exact hqprime.ne_one h1
    · exact hyq h2.symm
  have hsumdvd : q ∣ ∑ y ∈ Q.erase q, ∏ z ∈ Q.erase y, z := by
    apply Finset.dvd_sum
    intro y hy
    obtain ⟨hyq, hyQ⟩ := Finset.mem_erase.mp hy
    exact Finset.dvd_prod_of_mem (fun z => z) (Finset.mem_erase.mpr ⟨Ne.symm hyq, hqQ⟩)
  have hqD : q ∣ ∏ y ∈ Q, y := Finset.dvd_prod_of_mem (fun y => y) hqQ
  have hqN : q ∣ ∑ q' ∈ Q, ∏ y ∈ Q.erase q', y := by
    rw [hND]
    exact dvd_mul_of_dvd_right hqD r
  have hqNnot : ¬ q ∣ ∑ q' ∈ Q, ∏ y ∈ Q.erase q', y := by
    intro h
    have hsplit : (∏ y ∈ Q.erase q, y) + (∑ x ∈ Q.erase q, ∏ y ∈ Q.erase x, y)
        = ∑ x ∈ Q, ∏ y ∈ Q.erase x, y :=
      Finset.add_sum_erase Q (fun y => ∏ z ∈ Q.erase y, z) hqQ
    rw [← hsplit] at h
    have hsub : q ∣ ((∏ y ∈ Q.erase q, y) + (∑ x ∈ Q.erase q, ∏ y ∈ Q.erase x, y))
        - (∑ x ∈ Q.erase q, ∏ y ∈ Q.erase x, y) := Nat.dvd_sub h hsumdvd
    have heq : ((∏ y ∈ Q.erase q, y) + (∑ x ∈ Q.erase q, ∏ y ∈ Q.erase x, y))
        - (∑ x ∈ Q.erase q, ∏ y ∈ Q.erase x, y) = ∏ y ∈ Q.erase q, y := by omega
    rw [heq] at hsub
    exact hErase hsub
  exact hqNnot hqN