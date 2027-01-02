theorem t_one_arm_prime_dvd_cofactor_add_one (m p : ℕ) (hp : p ∈ m.primeFactors)
    (hderiv : (∑ q ∈ m.primeFactors, m / q) = 2 * m - 1) :
    p ∣ (m / p + 1) := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hm0 : m ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hT : p ∣ ∑ q ∈ m.primeFactors.erase p, m / q := by
    refine Finset.dvd_sum fun q hq => ?_
    have hqS : q ∈ m.primeFactors := Finset.mem_of_mem_erase hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hqS
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqS
    have hmul : q * (m / q) = m := Nat.mul_div_cancel' hqm
    have hdvd : p ∣ q * (m / q) := by rw [hmul]; exact hpm
    rcases hpp.dvd_mul.mp hdvd with h | h
    · exfalso
      have hpq : q = p := (hqprime.dvd_iff_eq hpp.ne_one).mp h
      exact hqp hpq
    · exact h
  obtain ⟨k, hk⟩ := hT
  have hsum : m / p + ∑ q ∈ m.primeFactors.erase p, m / q = 2 * m - 1 := by
    rw [Finset.add_sum_erase (s := m.primeFactors) (f := fun q => m / q) hp]
    exact hderiv
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hsub : m / p + p * k = 2 * m - 1 := by
    rw [hk] at hsum
    exact hsum
  have htwo : (2 * m - 1) + 1 = 2 * m := Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)
  have hX : m / p + 1 + p * k = 2 * m := by
    calc m / p + 1 + p * k = (m / p + p * k) + 1 := by ring
      _ = (2 * m - 1) + 1 := by rw [hsub]
      _ = 2 * m := htwo
  have hdvd2m : p ∣ 2 * m := dvd_mul_of_dvd_right hpm 2
  have hcomm : p * k + (m / p + 1) = 2 * m := by
    rw [add_comm (p * k)]
    exact hX
  have hfin : p ∣ p * k + (m / p + 1) := by
    rw [hcomm]
    exact hdvd2m
  exact (Nat.dvd_add_iff_right (dvd_mul_right p k)).mpr hfin

theorem t_one_arm_two_p_dvd_cofactor_add_one (m p : ℕ) (hodd : Odd m)
    (hp : p ∈ m.primeFactors)
    (hderiv : (∑ q ∈ m.primeFactors, m / q) = 2 * m - 1) :
    2 * p ∣ (m / p + 1) := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have h2not : ¬ (2 ∣ m) := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  have hne2 : p ≠ 2 := by
    rintro rfl
    exact h2not hpm
  have hpodd : Odd p := hpp.odd_of_ne_two hne2
  have hmp : p * (m / p) = m := Nat.mul_div_cancel' hpm
  have hmpodd : Odd (m / p) := by
    have h : Odd (p * (m / p)) := by rw [hmp]; exact hodd
    exact (Nat.odd_mul.mp h).2
  have h2 : 2 ∣ (m / p + 1) := even_iff_two_dvd.mp (Odd.add_one hmpodd)
  have hpdvd : p ∣ (m / p + 1) := t_one_arm_prime_dvd_cofactor_add_one m p hp hderiv
  have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hpodd
  exact hcop.mul_dvd_of_dvd_of_dvd h2 hpdvd

theorem t_one_arm_two_p_sq_dvd_M_add_p (m p : ℕ) (hodd : Odd m)
    (hp : p ∈ m.primeFactors)
    (hderiv : (∑ q ∈ m.primeFactors, m / q) = 2 * m - 1) :
    2 * p * p ∣ (m + p) := by
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have h2p : 2 * p ∣ (m / p + 1) := t_one_arm_two_p_dvd_cofactor_add_one m p hodd hp hderiv
  obtain ⟨t, ht⟩ := h2p
  have hmp : p * (m / p) = m := Nat.mul_div_cancel' hpm
  have h1 : m / p = 2 * p * t - 1 := (Nat.sub_eq_of_eq_add ht.symm).symm
  have hX : 0 < 2 * p * t := by
    rw [← ht]
    exact Nat.succ_pos (m / p)
  have hmul : m = p * (2 * p * t) - p := by
    calc m = p * (m / p) := hmp.symm
      _ = p * (2 * p * t - 1) := by rw [h1]
      _ = p * (2 * p * t) - p * 1 := by rw [Nat.mul_sub_left_distrib]
      _ = p * (2 * p * t) - p := by rw [Nat.mul_one]
  have hadd : m + p = p * (2 * p * t) := by
    rw [hmul]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right p hX)
  refine ⟨t, ?_⟩
  calc m + p = p * (2 * p * t) := hadd
    _ = 2 * p * p * t := by ring