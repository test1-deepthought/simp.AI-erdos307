import Mathlib
set_option maxHeartbeats 800000

theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp

theorem recip_lower_from_least_prime (N r : ℕ) (hN : 2 ≤ N) (hsq : Squarefree N)
    (hr : r ∈ N.primeFactors) (hcard : 2 ≤ N.primeFactors.card)
    (hmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (1 : ℚ) / (r : ℚ) + (N.primeFactors.card : ℚ) / (N : ℚ)
      - (1 : ℚ) / (r : ℚ) ^ 2 * (N.primeFactors.card : ℚ)
      ≤ ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
  have hposN : 0 < N := by omega
  have hqle : ∀ q ∈ N.primeFactors, q ≤ N := fun q hq =>
    Nat.le_of_dvd hposN (Nat.dvd_of_mem_primeFactors hq)
  have hqpos : ∀ q ∈ N.primeFactors, (0 : ℚ) < (q : ℚ) := fun q hq => by
    have : 0 < q := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_primeFactors hq) hposN
    exact_mod_cast this
  have hsplit : (1 : ℚ) / (r : ℚ) + ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹
      = ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
    rw [one_div]
    exact Finset.add_sum_erase (N.primeFactors) (fun q => (q : ℚ)⁻¹) hr
  have hstep : ∑ q ∈ N.primeFactors.erase r, (1 : ℚ) / (N : ℚ)
      ≤ ∑ q ∈ N.primeFactors.erase r, (q : ℚ)⁻¹ := by
    refine Finset.sum_le_sum (fun q hq => ?_)
    have hqs : q ∈ N.primeFactors := Finset.mem_of_mem_erase hq
    have hqN : (q : ℚ) ≤ (N : ℚ) := by exact_mod_cast hqle q hqs
    have h := one_div_le_one_div_of_le (hqpos q hqs) hqN
    simpa [one_div] using h
  have hcarder : (N.primeFactors.erase r).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hr
  have hsumconst : ∑ q ∈ N.primeFactors.erase r, (1 : ℚ) / (N : ℚ)
      = ((N.primeFactors.erase r).card : ℚ) / (N : ℚ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsumconst, hcarder] at hstep
  have hk1sub : ((N.primeFactors.card - 1 : ℕ) : ℚ) = (N.primeFactors.card : ℚ) - 1 := by
    have : 1 ≤ N.primeFactors.card := Finset.card_pos.mpr ⟨r, hr⟩
    rw [Nat.cast_sub this]
    norm_num
  rw [hk1sub] at hstep
  have herasecard : 1 ≤ (N.primeFactors.erase r).card := by
    rw [hcarder]; omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (N.primeFactors.erase r).card)
  have hqs : q ∈ N.primeFactors := Finset.mem_of_mem_erase hq
  have hqr : q ≠ r := Finset.ne_of_mem_erase hq
  have hqne : r ≠ q := fun h => hqr h.symm
  have hprimer : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqs
  have hcop : Nat.Coprime r q := (Nat.coprime_primes hprimer hqprime).mpr hqne
  have hdvd : r * q ∣ N :=
    hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hr)
      (Nat.dvd_of_mem_primeFactors hqs)
  have hNge : r * q ≤ N := Nat.le_of_dvd hposN hdvd
  have hrq : r ≤ q := hmin q hqs
  have hpows : r ^ 2 ≤ N := by
    have h1 : r * r ≤ r * q := Nat.mul_le_mul_left r hrq
    have h2 : r * q ≤ N := hNge
    calc r ^ 2 = r * r := by ring
      _ ≤ r * q := h1
      _ ≤ N := h2
  have hsqQ : (r : ℚ) ^ 2 ≤ (N : ℚ) := by
    have h1 : ((r ^ 2 : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast hpows
    have h2 : ((r ^ 2 : ℕ) : ℚ) = (r : ℚ) ^ 2 := by push_cast; ring
    rwa [h2] at h1
  have hrQ : (0 : ℚ) < (r : ℚ) := by
    have : 0 < r := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_primeFactors hr) hposN
    exact_mod_cast this
  have hNQ : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hposN
  have hk2 : (2 : ℚ) ≤ (N.primeFactors.card : ℚ) := by exact_mod_cast hcard
  have hkey : (1 : ℚ) / (N : ℚ) ≤ (N.primeFactors.card : ℚ) / (r : ℚ) ^ 2 := by
    have hkr : (r : ℚ) ^ 2 ≤ (N.primeFactors.card : ℚ) * (N : ℚ) := by
      nlinarith [hsqQ, hk2, hNQ, hrQ]
    have hdiff : (N.primeFactors.card : ℚ) / (r : ℚ) ^ 2 - (1 : ℚ) / (N : ℚ)
        = ((N.primeFactors.card : ℚ) * (N : ℚ) - (r : ℚ) ^ 2)
            / ((r : ℚ) ^ 2 * (N : ℚ)) := by
      field_simp
    have hnonneg : 0 ≤ (N.primeFactors.card : ℚ) / (r : ℚ) ^ 2 - (1 : ℚ) / (N : ℚ) := by
      rw [hdiff]
      apply div_nonneg
      · linarith [hkr]
      · positivity
    linarith [hnonneg]
  have hfinal : (1 : ℚ) / (r : ℚ) + (N.primeFactors.card : ℚ) / (N : ℚ)
      - (1 : ℚ) / (r : ℚ) ^ 2 * (N.primeFactors.card : ℚ)
      ≤ (1 : ℚ) / (r : ℚ) + (((N.primeFactors.card : ℚ) - 1) / (N : ℚ)) := by
    have hrew : (1 : ℚ) / (r : ℚ) ^ 2 * (N.primeFactors.card : ℚ)
        = (N.primeFactors.card : ℚ) / (r : ℚ) ^ 2 := by ring
    have hsub : ((N.primeFactors.card : ℚ) - 1) / (N : ℚ)
        = (N.primeFactors.card : ℚ) / (N : ℚ) - (1 : ℚ) / (N : ℚ) := by
      field_simp
    rw [hrew, hsub]
    linarith [hkey]
  linarith [hstep, hsplit, hfinal]

theorem cycle_least_prime_recip_lower (M N r : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcop : Nat.Coprime M N) (hsqM : Squarefree M) (hsqN : Squarefree N)
    (hMN : (∑ p ∈ M.primeFactors, M / p) = N)
    (hNM : (∑ q ∈ N.primeFactors, N / q) = M)
    (hr : r ∈ N.primeFactors) (hrmin : ∀ q ∈ N.primeFactors, r ≤ q) :
    (1 : ℚ) / (r : ℚ) + (N.primeFactors.card : ℚ) / N
      - (1 : ℚ) / (r : ℚ) ^ 2 * (N.primeFactors.card : ℚ)
      ≤ ∑ q ∈ N.primeFactors, (q : ℚ)⁻¹ := by
  have hcard1 : 1 ≤ N.primeFactors.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hcard2 : 2 ≤ N.primeFactors.card := by
    rcases Nat.lt_or_ge N.primeFactors.card 2 with h | h
    · exfalso
      have hcardeq : N.primeFactors.card = 1 := by omega
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcardeq
      have hqmem : q ∈ N.primeFactors := by rw [hq]; simp
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
      have hNq : N = q := by
        have h := prod_primeFactors_squarefree N hsqN
        rw [hq] at h
        simpa using h
      have hderiv : ∑ x ∈ N.primeFactors, N / x = 1 := by
        rw [hq, Finset.sum_singleton, hNq]
        exact Nat.div_self hqprime.pos
      have hM1 : M = 1 := by rw [← hNM]; exact hderiv
      omega
    · exact h
  exact recip_lower_from_least_prime N r hN hsqN hr hcard2 hrmin
