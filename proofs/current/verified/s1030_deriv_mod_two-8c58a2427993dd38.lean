theorem s1030_deriv_mod_two (s : ℕ) (hsq : Squarefree s)
    (hpr : ∀ p ∈ s.primeFactors, 7 ≤ p) :
    (∑ p ∈ s.primeFactors, s / p) % 2 = s.primeFactors.card % 2 := by
  have hsne : s ≠ 0 := hsq.ne_zero
  have hnodvd2 : ¬ (2 ∣ s) := by
    intro hd
    have hmem : (2 : ℕ) ∈ s.primeFactors := Nat.prime_two.mem_primeFactors hd hsne
    have h7 := hpr 2 hmem
    norm_num at h7
  have hterm : ∀ p ∈ s.primeFactors, (s / p) % 2 = 1 := by
    intro p hp
    have hpdvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
    have hppos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    have hsp : s = p * (s / p) := (Nat.mul_div_cancel' hpdvd).symm
    by_contra hcon
    have hmod0 : (s / p) % 2 = 0 := by omega
    have h2dvd : 2 ∣ s / p := Nat.dvd_iff_mod_eq_zero.mpr hmod0
    have h2s : 2 ∣ s := by
      rw [hsp, mul_comm]
      exact dvd_mul_of_dvd_left h2dvd p
    exact hnodvd2 h2s
  have hstep : ∀ p ∈ s.primeFactors, s / p = 2 * ((s / p) / 2) + 1 := by
    intro p hp
    have h := hterm p hp
    omega
  calc (∑ p ∈ s.primeFactors, s / p) % 2
      = (∑ p ∈ s.primeFactors, (2 * ((s / p) / 2) + 1)) % 2 := by
          rw [Finset.sum_congr rfl hstep]
    _ = (2 * (∑ p ∈ s.primeFactors, ((s / p) / 2)) + s.primeFactors.card) % 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            smul_eq_mul, mul_one]
    _ = s.primeFactors.card % 2 := by omega