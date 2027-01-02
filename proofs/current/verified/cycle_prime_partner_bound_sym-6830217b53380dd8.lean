theorem cycle_prime_partner_bound_sym (M N p : ℕ) (hM : 2 ≤ M)
    (hMN : (∑ r ∈ M.primeFactors, M / r) = N)
    (hp : p ∈ M.primeFactors) (hcard : 2 ≤ M.primeFactors.card) :
    M / p + p ≤ N := by
  have hTpos : 0 < (M.primeFactors.erase p).card := by
    rw [Finset.card_erase_of_mem hp]
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hTpos
  have hrne : r ≠ p := (Finset.mem_erase.mp hr).1
  have hrS : r ∈ M.primeFactors := (Finset.mem_erase.mp hr).2
  have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hrS
  have hp_dvd_M : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hr_dvd_M : r ∣ M := Nat.dvd_of_mem_primeFactors hrS
  have hp_dvd_div : p ∣ M / r := by
    have hM_eq : M = (M / r) * r := by
      exact (Nat.div_mul_cancel hr_dvd_M).symm
    have hp_dvd_prod : p ∣ (M / r) * r := by
      rw [← hM_eq]
      exact hp_dvd_M
    rcases (hpp.dvd_mul.mp hp_dvd_prod) with h | h
    · exact h
    · have hpr_eq : p = r := (Nat.prime_dvd_prime_iff_eq hpp hpr).mp h
      exact False.elim (hrne hpr_eq.symm)
  have hleM : r ≤ M := Nat.le_of_dvd (by omega) hr_dvd_M
  have hdivpos : 0 < M / r := Nat.div_pos hleM hpr.pos
  have hple : p ≤ M / r := Nat.le_of_dvd hdivpos hp_dvd_div
  have hsum_ge : p ≤ ∑ x ∈ M.primeFactors.erase p, M / x :=
    le_trans hple (Finset.single_le_sum (fun x _ => Nat.zero_le (M / x)) hr)
  have hdecomp : M / p + ∑ x ∈ M.primeFactors.erase p, M / x =
      ∑ x ∈ M.primeFactors, M / x :=
    Finset.add_sum_erase M.primeFactors (fun x => M / x) hp
  rw [← hMN, ← hdecomp]
  omega
