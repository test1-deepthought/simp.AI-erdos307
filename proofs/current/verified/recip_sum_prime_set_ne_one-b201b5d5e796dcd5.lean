-- simp.AI include begin: prime_not_dvd_deriv_sum sha256=87335c4123435f580e660fa9421ccf3e19137cd10b9a0184e696d38428c93ff2
theorem prime_not_dvd_deriv_sum (P : Finset ℕ) (hp : ∀ r ∈ P, Nat.Prime r) (p : ℕ) (hpP : p ∈ P) : ¬ (p ∣ ∑ q ∈ P, (∏ r ∈ P, r) / q) := by
  intro hdvd
  have hp_prime : Nat.Prime p := hp p hpP
  have hprod : ∀ q ∈ P, (∏ r ∈ P, r) = q * ∏ r ∈ P.erase q, r := by
    intro q hq
    have h := Finset.mul_prod_erase P (fun r => r) hq
    simpa using h.symm
  have hdiv : ∀ q ∈ P, (∏ r ∈ P, r) / q = ∏ r ∈ P.erase q, r := by
    intro q hq
    rw [hprod q hq]
    exact Nat.mul_div_cancel_left _ (hp q hq).pos
  have hnot : ¬ p ∣ ∏ r ∈ P.erase p, r := by
    have aux : ∀ s : Finset ℕ, (∀ r ∈ s, Nat.Prime r) → (∀ r ∈ s, r ≠ p) → ¬ p ∣ ∏ r ∈ s, r := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro _ _
          simp only [Finset.prod_empty]
          rw [Nat.dvd_one]
          exact hp_prime.ne_one
      | insert a s ha ih =>
          intro hs hne
          rw [Finset.prod_insert ha]
          intro hd
          rw [hp_prime.dvd_mul] at hd
          rcases hd with hd | hd
          · rcases (Nat.dvd_prime (hs a (Finset.mem_insert_self a s))).mp hd with h1 | h1
            · exact hp_prime.ne_one h1
            · exact hne a (Finset.mem_insert_self a s) h1.symm
          · exact ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
              (fun r hr => hne r (Finset.mem_insert_of_mem hr)) hd
    exact aux (P.erase p)
      (fun r hr => hp r (Finset.mem_of_mem_erase hr))
      (fun r hr => (Finset.mem_erase.mp hr).1)
  have hrest : ∀ q ∈ P.erase p, p ∣ (∏ r ∈ P, r) / q := by
    intro q hq
    rw [hdiv q (Finset.mem_of_mem_erase hq)]
    refine Finset.dvd_prod_of_mem (fun r => r) ?_
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hq).1 h.symm, hpP⟩
  have hsumrest : p ∣ ∑ q ∈ P.erase p, (∏ r ∈ P, r) / q := Finset.dvd_sum hrest
  have hsplit := Finset.add_sum_erase P (fun q => (∏ r ∈ P, r) / q) hpP
  have h2 : p ∣ (∏ r ∈ P, r) / p + ∑ q ∈ P.erase p, (∏ r ∈ P, r) / q := by
    rw [hsplit]
    exact hdvd
  have hdp : p ∣ (∏ r ∈ P, r) / p := (Nat.dvd_add_left hsumrest).mp h2
  rw [hdiv p hpP] at hdp
  exact hnot hdp
-- simp.AI include end: prime_not_dvd_deriv_sum

-- simp.AI include begin: recip_sum_eq_deriv_div sha256=ba9767667d74d59c9815adb7cdddf4647c85920a979415979a4fccaedf5c0770
theorem recip_sum_eq_deriv_div (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) : (∑ p ∈ P, (p : ℚ)⁻¹) = ((∑ p ∈ P, (∏ r ∈ P, r) / p : ℕ) : ℚ) / ((∏ r ∈ P, r : ℕ) : ℚ) := by
  have hRpos : 0 < ∏ r ∈ P, r := Finset.prod_pos (fun r hr => (hP r hr).pos)
  have hRne : ((∏ r ∈ P, r : ℕ) : ℚ) ≠ 0 := by
    have h : (∏ r ∈ P, r : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp hRpos
    exact_mod_cast h
  have hterm : ∀ p ∈ P, (p : ℚ)⁻¹ = (((∏ r ∈ P, r) / p : ℕ) : ℚ) / ((∏ r ∈ P, r : ℕ) : ℚ) := by
    intro p hp
    have hdvd : p ∣ ∏ r ∈ P, r := Finset.dvd_prod_of_mem (fun r => r) hp
    have hpne : (p : ℚ) ≠ 0 := by
      have h : p ≠ 0 := (hP p hp).pos.ne'
      exact_mod_cast h
    have hmul : ((∏ r ∈ P, r : ℕ) : ℚ) = (p : ℚ) * (((∏ r ∈ P, r) / p : ℕ) : ℚ) := by
      have hnat : p * ((∏ r ∈ P, r) / p) = ∏ r ∈ P, r := Nat.mul_div_cancel' hdvd
      calc ((∏ r ∈ P, r : ℕ) : ℚ) = ((p * ((∏ r ∈ P, r) / p) : ℕ) : ℚ) := by rw [hnat]
        _ = (p : ℚ) * (((∏ r ∈ P, r) / p : ℕ) : ℚ) := by push_cast; ring
    rw [eq_div_iff hRne, hmul, ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
  calc (∑ p ∈ P, (p : ℚ)⁻¹)
      = ∑ p ∈ P, (((∏ r ∈ P, r) / p : ℕ) : ℚ) / ((∏ r ∈ P, r : ℕ) : ℚ) :=
        Finset.sum_congr rfl hterm
    _ = (∑ p ∈ P, (((∏ r ∈ P, r) / p : ℕ) : ℚ)) / ((∏ r ∈ P, r : ℕ) : ℚ) :=
        (Finset.sum_div _ _ _).symm
    _ = ((∑ p ∈ P, (∏ r ∈ P, r) / p : ℕ) : ℚ) / ((∏ r ∈ P, r : ℕ) : ℚ) := by
        congr 1
        push_cast
        rfl
-- simp.AI include end: recip_sum_eq_deriv_div

theorem recip_sum_prime_set_ne_one (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) : (∑ p ∈ P, (p : ℚ)⁻¹) ≠ 1 := by
  intro h
  have hRpos : 0 < ∏ r ∈ P, r := Finset.prod_pos (fun r hr => (hP r hr).pos)
  have hRne : ((∏ r ∈ P, r : ℕ) : ℚ) ≠ 0 := by
    have hne : (∏ r ∈ P, r : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp hRpos
    exact_mod_cast hne
  have hPnon : P.Nonempty := by
    by_contra hne
    have hzero : (∑ p ∈ P, (p : ℚ)⁻¹) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exact absurd ⟨p, hp⟩ hne
    rw [hzero] at h
    exact zero_ne_one h
  obtain ⟨p, hp⟩ := hPnon
  have hcast : ((∑ q ∈ P, (∏ r ∈ P, r) / q : ℕ) : ℚ) = ((∏ r ∈ P, r : ℕ) : ℚ) := by
    have h' := h
    rw [recip_sum_eq_deriv_div P hP] at h'
    rw [div_eq_iff hRne] at h'
    simpa using h'
  have hDP : (∑ q ∈ P, (∏ r ∈ P, r) / q : ℕ) = ∏ r ∈ P, r := by exact_mod_cast hcast
  have hdvd : p ∣ ∑ q ∈ P, (∏ r ∈ P, r) / q := by
    rw [hDP]
    exact Finset.dvd_prod_of_mem (fun r => r) hp
  exact (prime_not_dvd_deriv_sum P hP p hp) hdvd
