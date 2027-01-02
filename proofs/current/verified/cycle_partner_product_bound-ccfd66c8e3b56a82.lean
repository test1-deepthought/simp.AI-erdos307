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

theorem cycle_prime_partner_bound_direct (M N q : ℕ) (hN : 2 ≤ N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M)
    (hq : q ∈ N.primeFactors) (hcard : 2 ≤ N.primeFactors.card) :
    N / q + q ≤ M := by
  have hTpos : 0 < (N.primeFactors.erase q).card := by
    rw [Finset.card_erase_of_mem hq]
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hTpos
  have hrne : r ≠ q := (Finset.mem_erase.mp hr).1
  have hrS : r ∈ N.primeFactors := (Finset.mem_erase.mp hr).2
  have hpq : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hrS
  have hq_dvd_N : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hr_dvd_N : r ∣ N := Nat.dvd_of_mem_primeFactors hrS
  have hq_dvd_div : q ∣ N / r := by
    have hN_eq : N = (N / r) * r := by
      exact (Nat.div_mul_cancel hr_dvd_N).symm
    have hq_dvd_prod : q ∣ (N / r) * r := by
      rw [← hN_eq]
      exact hq_dvd_N
    rcases (hpq.dvd_mul.mp hq_dvd_prod) with h | h
    · exact h
    · have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hpq hpr).mp h
      exact False.elim (hrne hqr.symm)
  have hleN : r ≤ N := Nat.le_of_dvd (by omega) hr_dvd_N
  have hdivpos : 0 < N / r := Nat.div_pos hleN hpr.pos
  have hqle : q ≤ N / r := Nat.le_of_dvd hdivpos hq_dvd_div
  have hsum_ge : q ≤ ∑ x ∈ N.primeFactors.erase q, N / x :=
    le_trans hqle (Finset.single_le_sum (fun x _ => Nat.zero_le (N / x)) hr)
  have hdecomp : N / q + ∑ x ∈ N.primeFactors.erase q, N / x =
      ∑ x ∈ N.primeFactors, N / x :=
    Finset.add_sum_erase N.primeFactors (fun x => N / x) hq
  rw [← hNM, ← hdecomp]
  omega

theorem cycle_partner_product_bound (M N p q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hMN : (∑ r ∈ M.primeFactors, M / r) = N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M)
    (hp : p ∈ M.primeFactors) (hq : q ∈ N.primeFactors)
    (hcardM : 2 ≤ M.primeFactors.card) (hcardN : 2 ≤ N.primeFactors.card) :
    (M / p + p) * (N / q + q) ≤ M * N := by
  have h1 := cycle_prime_partner_bound_sym M N p hM hMN hp hcardM
  have h2 := cycle_prime_partner_bound_direct M N q hN hNM hq hcardN
  have h3 : (M / p + p) * (N / q + q) ≤ N * M := Nat.mul_le_mul h1 h2
  simpa [Nat.mul_comm] using h3
