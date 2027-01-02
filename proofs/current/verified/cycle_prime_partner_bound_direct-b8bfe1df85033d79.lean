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
