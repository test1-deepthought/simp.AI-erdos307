import Mathlib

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

-- simp.AI include begin: rat_mul_ne_one_of_common_prime sha256=4f503ed63828212eaeaa08d2ab4a248ae25b0e8cc77df2c567a734b58f17c1d8
theorem rat_mul_ne_one_of_common_prime (a b c d r : ℕ) (hr : Nat.Prime r)
    (hb : b ≠ 0) (hd : d ≠ 0)
    (hrb : r ∣ b) (hra : ¬ r ∣ a) (hrd : r ∣ d) (hrc : ¬ r ∣ c) :
    (a : ℚ) / b * ((c : ℚ) / d) ≠ 1 := by
  intro h
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hbq hdq), one_mul] at h
  have hnat : a * c = b * d := by exact_mod_cast h
  have hbd : r ∣ b * d := dvd_mul_of_dvd_left hrb d
  rw [← hnat] at hbd
  rcases (Nat.Prime.dvd_mul hr).mp hbd with h2 | h2
  · exact hra h2
  · exact hrc h2
-- simp.AI include end: rat_mul_ne_one_of_common_prime



theorem recip_product_one_sets_disjoint (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (h : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) : ∀ r, r ∈ P → r ∈ Q → False := by
  intro r hrP hrQ
  rw [recip_sum_eq_deriv_div P hP, recip_sum_eq_deriv_div Q hQ] at h
  have hPb : (∏ p ∈ P, p) ≠ 0 := (Finset.prod_pos (fun p hp => (hP p hp).pos)).ne'
  have hQb : (∏ q ∈ Q, q) ≠ 0 := (Finset.prod_pos (fun q hq => (hQ q hq).pos)).ne'
  exact absurd h (rat_mul_ne_one_of_common_prime
    (∑ p ∈ P, (∏ t ∈ P, t) / p) (∏ p ∈ P, p)
    (∑ q ∈ Q, (∏ t ∈ Q, t) / q) (∏ q ∈ Q, q)
    r (hP r hrP) hPb hQb
    (Finset.dvd_prod_of_mem (fun t => t) hrP)
    (prime_not_dvd_deriv_sum P hP r hrP)
    (Finset.dvd_prod_of_mem (fun t => t) hrQ)
    (prime_not_dvd_deriv_sum Q hQ r hrQ))
