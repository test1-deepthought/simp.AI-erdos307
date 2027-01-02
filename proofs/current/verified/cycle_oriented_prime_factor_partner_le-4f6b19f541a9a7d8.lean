import Mathlib

theorem cycle_oriented_prime_factor_partner_le (M N q : ℕ) (hN : 2 ≤ N)
    (hsqN : Squarefree N)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M)
    (hq : q ∈ N.primeFactors) :
    N / q + (N.primeFactors.card - 1) * q ≤ M := by
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqdiv : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hterm : ∀ r ∈ N.primeFactors.erase q, q ≤ N / r := by
    intro r hr
    have hrmem : r ∈ N.primeFactors := (Finset.mem_erase.mp hr).2
    have hrne : r ≠ q := (Finset.mem_erase.mp hr).1
    have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hrmem
    have hrdiv : r ∣ N := Nat.dvd_of_mem_primeFactors hrmem
    have hqne : q ≠ r := Ne.symm hrne
    have hcop : Nat.Coprime q r :=
      (Nat.coprime_primes hqprime hrprime).mpr hqne
    have hNmul : r * (N / r) = N := Nat.mul_div_cancel' hrdiv
    have hqNmul : q ∣ r * (N / r) := by
      rwa [hNmul]
    have hqdivnr : q ∣ N / r := hcop.dvd_of_dvd_mul_left hqNmul
    have hdivpos : 0 < N / r := by
      by_contra h
      have hzero : N / r = 0 := Nat.eq_zero_of_not_pos h
      have hNzero : N = 0 := by rw [← hNmul, hzero, mul_zero]
      omega
    exact Nat.le_of_dvd hdivpos hqdivnr
  have hsumq : (N.primeFactors.erase q).card * q ≤
      ∑ r ∈ N.primeFactors.erase q, N / r := by
    have hle : ∑ r ∈ N.primeFactors.erase q, q ≤
        ∑ r ∈ N.primeFactors.erase q, N / r :=
      Finset.sum_le_sum (fun r hr => hterm r hr)
    simpa [Finset.sum_const, smul_eq_mul] using hle
  have hcardErase : (N.primeFactors.erase q).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hq
  have hsumq' : (N.primeFactors.card - 1) * q ≤
      ∑ r ∈ N.primeFactors.erase q, N / r := by
    simpa [hcardErase] using hsumq
  have hsplit : M = N / q + ∑ r ∈ N.primeFactors.erase q, N / r := by
    rw [← hNM]
    exact (Finset.add_sum_erase N.primeFactors (fun r => N / r) hq).symm
  calc
    N / q + (N.primeFactors.card - 1) * q
        ≤ N / q + ∑ r ∈ N.primeFactors.erase q, N / r :=
          Nat.add_le_add_left hsumq' (N / q)
    _ = M := hsplit.symm
