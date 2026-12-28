-- simp.AI include begin: cycle_side_recip_sum_mod_r_sq sha256=1bdfc9bd63ed2aab4007fc2c4d4a611af423d137fac00224da23917c81311a6c
-- simp.AI include begin: cycle_max_side_r_split sha256=76c74efdbd71f9e74c27c6437ffa25bac2861d06c74425b42bb9b51b956d6e80
theorem cycle_max_side_r_split (M N r : ℕ) (hrp : Nat.Prime r) (hrM : r ∈ M.primeFactors)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N) :
    ∃ D : ℕ, N = M / r + r * D := by
  have hdvdM : r ∣ M := (Nat.mem_primeFactors.mp hrM).2.1
  have hsplit : (∑ p ∈ M.primeFactors, M / p)
      = M / r + ∑ p ∈ M.primeFactors.erase r, M / p := by
    rw [← Finset.add_sum_erase M.primeFactors (fun p => M / p) hrM]
  have hS : r ∣ ∑ p ∈ M.primeFactors.erase r, M / p := by
    apply Finset.dvd_sum
    intro p hp
    rw [Finset.mem_erase] at hp
    obtain ⟨hpr, hp_mem⟩ := hp
    obtain ⟨hpprime, hp_dvd, -⟩ := Nat.mem_primeFactors.mp hp_mem
    have hrp_ne : r ≠ p := fun h => hpr h.symm
    have hnotdvd : ¬ r ∣ p := by
      intro h
      rcases hpprime.eq_one_or_self_of_dvd r h with h1 | h1
      · exact hrp.ne_one h1
      · exact hrp_ne h1
    have hmul : r ∣ (M / p) * p := by
      rw [Nat.div_mul_cancel hp_dvd]
      exact hdvdM
    rcases (Nat.Prime.dvd_mul hrp).mp hmul with h1 | h1
    · exact h1
    · exact absurd h1 hnotdvd
  obtain ⟨D, hD⟩ := hS
  exact ⟨D, by rw [← hMN, hsplit, hD]⟩
-- simp.AI include end: cycle_max_side_r_split

theorem cycle_side_recip_sum_mod_r_sq
    (M N r : ℕ) (hr : Nat.Prime r)
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hrM : r ∈ M.primeFactors) (hrN : r ∉ N.primeFactors) :
    (∑ q ∈ N.primeFactors, ((q : ZMod (r * r))⁻¹)) = (r : ZMod (r * r)) := by
  have hr_dvd_M : r ∣ M := (Nat.mem_primeFactors.mp hrM).2.1
  obtain ⟨D, hD⟩ := cycle_max_side_r_split M N r hr hrM hMN
  have hMr : r * (M / r) = M := by
    rw [Nat.mul_comm]; exact Nat.div_mul_cancel hr_dvd_M
  have hkey : r * N = M + r * r * D := by
    rw [hD, Nat.mul_add, hMr, mul_assoc]
  have hMcast : ((M : ℕ) : ZMod (r * r)) = (r : ZMod (r * r)) * (N : ZMod (r * r)) := by
    have hcast : ((r * N : ℕ) : ZMod (r * r)) = ((M + r * r * D : ℕ) : ZMod (r * r)) := by
      rw [hkey]
    have hzero : ((r * r * D : ℕ) : ZMod (r * r)) = 0 := by
      rw [Nat.cast_mul, show ((r * r : ℕ) : ZMod (r * r)) = 0 from ZMod.natCast_self (r * r),
        zero_mul]
    have h2 : ((M + r * r * D : ℕ) : ZMod (r * r)) = (M : ZMod (r * r)) := by
      rw [Nat.cast_add, hzero, add_zero]
    have h3 : ((r * N : ℕ) : ZMod (r * r)) =
        (r : ZMod (r * r)) * (N : ZMod (r * r)) := by
      rw [Nat.cast_mul]
    rw [h3, h2] at hcast
    exact hcast.symm
  have hunit : ∀ q ∈ N.primeFactors, IsUnit (q : ZMod (r * r)) := by
    intro q hq
    obtain ⟨hqprime, -, -⟩ := Nat.mem_primeFactors.mp hq
    have hqr : q ≠ r := by
      intro h; exact hrN (h ▸ hq)
    have hnotdvd : ¬ q ∣ r * r := by
      intro h
      rcases (Nat.Prime.dvd_mul hqprime).mp h with h1 | h1
      · rcases hr.eq_one_or_self_of_dvd q h1 with h0 | h0
        · exact hqprime.ne_one h0
        · exact hqr h0
      · rcases hr.eq_one_or_self_of_dvd q h1 with h0 | h0
        · exact hqprime.ne_one h0
        · exact hqr h0
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.Prime.coprime_iff_not_dvd hqprime).mpr hnotdvd
  have hterm : ∀ q ∈ N.primeFactors,
      ((N / q : ℕ) : ZMod (r * r)) = (N : ZMod (r * r)) * (q : ZMod (r * r))⁻¹ := by
    intro q hq
    have hqdvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmulq : ((N / q : ℕ) : ZMod (r * r)) * (q : ZMod (r * r)) =
        (N : ZMod (r * r)) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hqdvd]
    have hqinv : (q : ZMod (r * r)) * (q : ZMod (r * r))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit (q : ZMod (r * r)) (hunit q hq)
    calc ((N / q : ℕ) : ZMod (r * r))
        = ((N / q : ℕ) : ZMod (r * r)) * ((q : ZMod (r * r)) * (q : ZMod (r * r))⁻¹) := by
          rw [hqinv, mul_one]
      _ = (((N / q : ℕ) : ZMod (r * r)) * (q : ZMod (r * r))) *
            (q : ZMod (r * r))⁻¹ := by
          rw [mul_assoc]
      _ = (N : ZMod (r * r)) * (q : ZMod (r * r))⁻¹ := by rw [hmulq]
  have hsumNq : (∑ q ∈ N.primeFactors, (N : ZMod (r * r)) * (q : ZMod (r * r))⁻¹) =
      (M : ZMod (r * r)) := by
    rw [← hNM, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun q hq => (hterm q hq).symm)
  have hmulsum : (N : ZMod (r * r)) * (∑ q ∈ N.primeFactors, ((q : ZMod (r * r))⁻¹)) =
      (N : ZMod (r * r)) * (r : ZMod (r * r)) := by
    rw [Finset.mul_sum, hsumNq, hMcast]
    exact mul_comm _ _
  have hunitN : IsUnit (N : ZMod (r * r)) := by
    rw [ZMod.isUnit_iff_coprime]
    have h1 : Nat.Coprime r N := hcop.coprime_dvd_left hr_dvd_M
    have h2 : Nat.Coprime N r := h1.symm
    exact h2.mul_right h2
  have hinvN : (N : ZMod (r * r))⁻¹ * (N : ZMod (r * r)) = 1 :=
    ZMod.inv_mul_of_unit (N : ZMod (r * r)) hunitN
  calc (∑ q ∈ N.primeFactors, ((q : ZMod (r * r))⁻¹))
      = (N : ZMod (r * r))⁻¹ *
          ((N : ZMod (r * r)) * (∑ q ∈ N.primeFactors, ((q : ZMod (r * r))⁻¹))) := by
        rw [← mul_assoc, hinvN, one_mul]
    _ = (N : ZMod (r * r))⁻¹ * ((N : ZMod (r * r)) * (r : ZMod (r * r))) := by
        rw [hmulsum]
    _ = (r : ZMod (r * r)) := by rw [← mul_assoc, hinvN, one_mul]
-- simp.AI include end: cycle_side_recip_sum_mod_r_sq

theorem cycle_side_cofactor_congruence_mod_r_sq
    (M N r : ℕ) (hr : Nat.Prime r)
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hcop : Nat.Coprime M N)
    (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hrM : r ∈ M.primeFactors) (hrN : r ∉ N.primeFactors) :
    (M : ZMod (r * r)) = (r : ZMod (r * r)) * (N : ZMod (r * r)) := by
  have hr_dvd_M : r ∣ M := (Nat.mem_primeFactors.mp hrM).2.1
  obtain ⟨D, hD⟩ := cycle_max_side_r_split M N r hr hrM hMN
  have hMr : r * (M / r) = M := by
    rw [Nat.mul_comm]; exact Nat.div_mul_cancel hr_dvd_M
  have hkey : r * N = M + r * r * D := by
    rw [hD, Nat.mul_add, hMr, mul_assoc]
  have hMcast : ((M : ℕ) : ZMod (r * r)) = (r : ZMod (r * r)) * (N : ZMod (r * r)) := by
    have hcast : ((r * N : ℕ) : ZMod (r * r)) = ((M + r * r * D : ℕ) : ZMod (r * r)) := by
      rw [hkey]
    have hzero : ((r * r * D : ℕ) : ZMod (r * r)) = 0 := by
      rw [Nat.cast_mul, show ((r * r : ℕ) : ZMod (r * r)) = 0 from ZMod.natCast_self (r * r),
        zero_mul]
    have h2 : ((M + r * r * D : ℕ) : ZMod (r * r)) = (M : ZMod (r * r)) := by
      rw [Nat.cast_add, hzero, add_zero]
    have h3 : ((r * N : ℕ) : ZMod (r * r)) =
        (r : ZMod (r * r)) * (N : ZMod (r * r)) := by
      rw [Nat.cast_mul]
    rw [h3, h2] at hcast
    exact hcast.symm
  exact hMcast
