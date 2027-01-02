import Mathlib

-- simp.AI include begin: cycle_oriented_prime_factor_partner_double_le sha256=b682e59a2cf391488b3de7440b10724ec315c3c9b1491cb2696f35edd9d66b32
theorem cycle_oriented_prime_factor_partner_double_le (M N q : ℕ) (hN : 2 ≤ N)
    (hcard : 3 ≤ N.primeFactors.card)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M)
    (hq : q ∈ N.primeFactors) :
    N / q + (N.primeFactors.card - 1) * (2 * q) ≤ M := by
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqdiv : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hterm : ∀ r ∈ N.primeFactors.erase q, 2 * q ≤ N / r := by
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
    obtain ⟨m, hm⟩ := hqdivnr
    have hne_m : m ≠ 1 := by
      intro hm1
      subst m
      have hNqr : N = q * r := by
        rw [← hNmul, hm]
        ring
      have hpfN : N.primeFactors = {q, r} := by
        rw [hNqr, Nat.primeFactors_mul hqprime.ne_zero hrprime.ne_zero,
          hqprime.primeFactors, hrprime.primeFactors]
        ext s
        simp [hqne, Ne.symm hqne]
      have hcard2 : N.primeFactors.card = 2 := by
        rw [hpfN]
        simp [hqne]
      omega
    have hm0 : m ≠ 0 := by
      intro hm0
      subst m
      have hzero : N / r = 0 := by simpa using hm
      omega
    have hm2 : 2 ≤ m := by omega
    have htwo : q * 2 ≤ q * m := Nat.mul_le_mul_left q hm2
    rw [hm]
    simpa [Nat.mul_comm] using htwo
  have hsumq : (N.primeFactors.erase q).card * (2 * q) ≤
      ∑ r ∈ N.primeFactors.erase q, N / r := by
    have hle : ∑ r ∈ N.primeFactors.erase q, 2 * q ≤
        ∑ r ∈ N.primeFactors.erase q, N / r :=
      Finset.sum_le_sum (fun r hr => hterm r hr)
    simpa [Finset.sum_const, smul_eq_mul] using hle
  have hcardErase : (N.primeFactors.erase q).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hq
  have hsumq' : (N.primeFactors.card - 1) * (2 * q) ≤
      ∑ r ∈ N.primeFactors.erase q, N / r := by
    simpa [hcardErase] using hsumq
  have hsplit : M = N / q + ∑ r ∈ N.primeFactors.erase q, N / r := by
    rw [← hNM]
    exact (Finset.add_sum_erase N.primeFactors (fun r => N / r) hq).symm
  calc
    N / q + (N.primeFactors.card - 1) * (2 * q)
        ≤ N / q + ∑ r ∈ N.primeFactors.erase q, N / r :=
          Nat.add_le_add_left hsumq' (N / q)
    _ = M := hsplit.symm
-- simp.AI include end: cycle_oriented_prime_factor_partner_double_le
set_option linter.unusedVariables false

theorem cycle_oriented_prime_partner_self_floor (M N q : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hcard : 3 ≤ N.primeFactors.card)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = M)
    (hq : q ∈ N.primeFactors) (hlt : M < N) :
    M + q * ((N.primeFactors.card - 1) * (2 * q)) + 2 ≤ q * M + q := by
  have hdouble := cycle_oriented_prime_factor_partner_double_le M N q hN hcard hNM hq
  set d : ℕ := N / q with hddef
  set C : ℕ := (N.primeFactors.card - 1) * (2 * q) with hCdef
  have hdC : d + C ≤ M := by
    simpa [d, C] using hdouble
  have hqpos : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
  have hdivmod : q * d + N % q = N := by
    have h := Nat.div_add_mod N q
    simpa [d] using h
  have hmodlt : N % q < q := Nat.mod_lt N hqpos
  have hM2 : M + 2 ≤ q * d + q := by
    omega
  have hmul : q * (d + C) ≤ q * M := Nat.mul_le_mul_left q hdC
  have hqC : q * d + q * C ≤ q * M := by
    rwa [Nat.mul_add] at hmul
  have hchain : M + 2 + q * C ≤ q * d + q + q * C :=
    Nat.add_le_add_right hM2 (q * C)
  have hlast : M + q * C + 2 ≤ q * M + q := by
    omega
  simpa [C, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlast
