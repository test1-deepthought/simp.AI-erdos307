import Mathlib
set_option linter.unusedVariables false

theorem cycle_oriented_prime_factor_partner_six_le (M N q : ℕ) (hN : 2 ≤ N)
    (hcard : 4 ≤ N.primeFactors.card)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M)
    (hq : q ∈ N.primeFactors) :
    N / q + (N.primeFactors.card - 1) * (6 * q) ≤ M := by
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqdiv : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hterm : ∀ r ∈ N.primeFactors.erase q, 6 * q ≤ N / r := by
    intro r hr
    have hrmem : r ∈ N.primeFactors := (Finset.mem_erase.mp hr).2
    have hrne : r ≠ q := (Finset.mem_erase.mp hr).1
    have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hrmem
    have hrdiv : r ∣ N := Nat.dvd_of_mem_primeFactors hrmem
    have hqne : q ≠ r := Ne.symm hrne
    have hA2 : 2 ≤ ((N.primeFactors.erase q).erase r).card := by
      have h1 : (N.primeFactors.erase q).card = N.primeFactors.card - 1 :=
        Finset.card_erase_of_mem hq
      have hrmem' : r ∈ N.primeFactors.erase q := Finset.mem_erase.mpr ⟨hrne, hrmem⟩
      have h3 : ((N.primeFactors.erase q).erase r).card
          = (N.primeFactors.erase q).card - 1 := Finset.card_erase_of_mem hrmem'
      omega
    obtain ⟨s, hs, t, ht, hst⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((N.primeFactors.erase q).erase r).card)
    have hsmem : s ∈ N.primeFactors :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2
    have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
    have hsq : s ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
    have htmem : t ∈ N.primeFactors :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2
    have htr : t ≠ r := (Finset.mem_erase.mp ht).1
    have htq : t ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have hsprime : Nat.Prime s := Nat.prime_of_mem_primeFactors hsmem
    have htprime : Nat.Prime t := Nat.prime_of_mem_primeFactors htmem
    have hNmul : r * (N / r) = N := Nat.mul_div_cancel' hrdiv
    have hqX : q ∣ N / r := by
      have hqN : q ∣ r * (N / r) := by rwa [hNmul]
      exact ((Nat.coprime_primes hqprime hrprime).mpr hqne).dvd_of_dvd_mul_left hqN
    have hsX : s ∣ N / r := by
      have hsN : s ∣ N := Nat.dvd_of_mem_primeFactors hsmem
      have hsNm : s ∣ r * (N / r) := by rwa [hNmul]
      exact ((Nat.coprime_primes hsprime hrprime).mpr hsr).dvd_of_dvd_mul_left hsNm
    have htX : t ∣ N / r := by
      have htN : t ∣ N := Nat.dvd_of_mem_primeFactors htmem
      have htNm : t ∣ r * (N / r) := by rwa [hNmul]
      exact ((Nat.coprime_primes htprime hrprime).mpr htr).dvd_of_dvd_mul_left htNm
    obtain ⟨m, hm⟩ := hqX
    have hsm : s ∣ m := by
      have hqs : Nat.Coprime s q := (Nat.coprime_primes hsprime hqprime).mpr hsq
      have hsX' : s ∣ q * m := by rw [← hm]; exact hsX
      exact hqs.dvd_of_dvd_mul_left hsX'
    have htm : t ∣ m := by
      have htq' : Nat.Coprime t q := (Nat.coprime_primes htprime hqprime).mpr htq
      have htX' : t ∣ q * m := by rw [← hm]; exact htX
      exact htq'.dvd_of_dvd_mul_left htX'
    obtain ⟨m1, hm1⟩ := hsm
    have htm1 : t ∣ m1 := by
      have hts : Nat.Coprime t s := (Nat.coprime_primes htprime hsprime).mpr (Ne.symm hst)
      have htm' : t ∣ s * m1 := by rw [← hm1]; exact htm
      exact hts.dvd_of_dvd_mul_left htm'
    obtain ⟨u, hu⟩ := htm1
    have hmval : m = s * (t * u) := by rw [hm1, hu]
    have hst6 : 6 ≤ s * t := by
      have hsp2 : 2 ≤ s := hsprime.two_le
      have htp2 : 2 ≤ t := htprime.two_le
      rcases lt_or_ge s t with hlt | hge
      · have ht3 : 3 ≤ t := by omega
        nlinarith [hsp2, ht3]
      · have hs3 : 3 ≤ s := by omega
        nlinarith [hs3, htp2]
    have hdivpos : 0 < N / r := by
      by_contra h
      have hzero : N / r = 0 := Nat.eq_zero_of_not_pos h
      have hNzero : N = 0 := by rw [← hNmul, hzero, mul_zero]
      omega
    have hmpos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
      rw [hm0] at hm
      rw [mul_zero] at hm
      omega
    have hu1 : 1 ≤ u := by
      by_contra h
      have hu0 : u = 0 := by omega
      rw [hu0] at hmval
      simp only [mul_zero] at hmval
      rw [hmval] at hm
      rw [mul_zero] at hm
      omega
    have hs6 : 6 ≤ m := by
      rw [hmval]
      have h1 : s * (t * 1) ≤ s * (t * u) :=
        Nat.mul_le_mul_left s (Nat.mul_le_mul_left t hu1)
      have h2 : s * (t * 1) = s * t := by ring
      omega
    rw [hm]
    have h60 : 6 * q = q * 6 := by ring
    rw [h60]
    exact Nat.mul_le_mul_left q hs6
  have hsumq : (N.primeFactors.erase q).card * (6 * q) ≤
      ∑ r ∈ N.primeFactors.erase q, N / r := by
    have hle : ∑ r ∈ N.primeFactors.erase q, 6 * q ≤
        ∑ r ∈ N.primeFactors.erase q, N / r :=
      Finset.sum_le_sum (fun r hr => hterm r hr)
    simpa [Finset.sum_const, smul_eq_mul] using hle
  have hcardErase : (N.primeFactors.erase q).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hq
  have hsumq' : (N.primeFactors.card - 1) * (6 * q) ≤
      ∑ r ∈ N.primeFactors.erase q, N / r := by
    simpa [hcardErase] using hsumq
  have hsplit : M = N / q + ∑ r ∈ N.primeFactors.erase q, N / r := by
    rw [← hNM]
    exact (Finset.add_sum_erase N.primeFactors (fun r => N / r) hq).symm
  calc
    N / q + (N.primeFactors.card - 1) * (6 * q)
        ≤ N / q + ∑ r ∈ N.primeFactors.erase q, N / r :=
          Nat.add_le_add_left hsumq' (N / q)
    _ = M := hsplit.symm
