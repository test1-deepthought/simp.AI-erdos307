import Mathlib

theorem cycle_235p_q_sq_linear_congruence (p N q : ℕ) (hN : N = 31 * p + 30)
    (hsqN : Squarefree N) (hq : q ∈ N.primeFactors)
    (hNM : (∑ r ∈ N.primeFactors, N / r) = 30 * p) :
    (q : ℤ) ^ 2 ∣ (p : ℤ) * (30 * (q : ℤ) - 31) - 30 := by
  have hsum_mod : (∑ r ∈ N.primeFactors, N / r) % q = (N / q) % q := by
    have hqprime : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
    have hqD : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hsplit := Finset.sum_erase_add N.primeFactors (fun r => N / r) hq
    have hdvd : q ∣ ∑ r ∈ N.primeFactors.erase q, N / r := by
      apply Finset.dvd_sum
      intro r hr
      have hrne : r ≠ q := (Finset.mem_erase.mp hr).1
      have hrmem : r ∈ N.primeFactors := (Finset.mem_erase.mp hr).2
      have hrprime : Nat.Prime r := (Nat.mem_primeFactors.mp hrmem).1
      have hrD : r ∣ N := (Nat.mem_primeFactors.mp hrmem).2.1
      have hmul : N = r * (N / r) := (Nat.mul_div_cancel' hrD).symm
      have hq_prod : q ∣ r * (N / r) := by
        rw [← hmul]
        exact hqD
      rcases hqprime.dvd_mul.mp hq_prod with hqr | hqr
      · exfalso
        have heq : q = r := (Nat.prime_dvd_prime_iff_eq hqprime hrprime).mp hqr
        exact hrne heq.symm
      · exact hqr
    obtain ⟨k, hk⟩ := hdvd
    have hsum_eq : (∑ r ∈ N.primeFactors, N / r) = N / q + q * k := by
      rw [← hsplit, hk, add_comm]
    rw [hsum_eq]
    exact Nat.add_mul_mod_self_left (N / q) q k
  have hmod : (30 * p) % q = (N / q) % q := by
    rw [← hNM]
    exact hsum_mod
  have hcong : (q : ℤ) ∣ (30 * (p : ℤ) - ((N / q : ℕ) : ℤ)) := by
    have hA : q * (30 * p / q) + (30 * p) % q = 30 * p := Nat.div_add_mod (30 * p) q
    have hB : q * ((N / q) / q) + (N / q) % q = N / q := Nat.div_add_mod (N / q) q
    have h1 : ((30 * p : ℕ) : ℤ)
        = (q : ℤ) * (((30 * p) / q : ℕ) : ℤ) + (((30 * p) % q : ℕ) : ℤ) := by
      exact_mod_cast hA.symm
    have h2 : ((N / q : ℕ) : ℤ)
        = (q : ℤ) * (((N / q) / q : ℕ) : ℤ) + (((N / q) % q : ℕ) : ℤ) := by
      exact_mod_cast hB.symm
    have hc : ((30 * p : ℕ) : ℤ) = 30 * (p : ℤ) := by push_cast; ring
    have hr : (((30 * p) % q : ℕ) : ℤ) = (((N / q) % q : ℕ) : ℤ) := by rw [hmod]
    refine ⟨(((30 * p) / q : ℕ) : ℤ) - (((N / q) / q : ℕ) : ℤ), ?_⟩
    have hd : (q : ℤ) * ((((30 * p) / q : ℕ) : ℤ) - (((N / q) / q : ℕ) : ℤ))
        = (q : ℤ) * (((30 * p) / q : ℕ) : ℤ)
          - (q : ℤ) * (((N / q) / q : ℕ) : ℤ) := by ring
    rw [hd]
    linarith [h1, h2, hc, hr]
  have hqD : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  obtain ⟨m, hm⟩ := hcong
  have hqd : (q : ℤ) * ((N / q : ℕ) : ℤ) = (N : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hqD)
  have hsqdiv : (q : ℤ) ^ 2 ∣ 30 * (p : ℤ) * q - (N : ℤ) := by
    refine ⟨m, ?_⟩
    have h2 : (q : ℤ) * (30 * (p : ℤ) - ((N / q : ℕ) : ℤ)) = (q : ℤ)^2 * m := by
      rw [hm]; ring
    rw [← h2]
    rw [mul_sub, hqd]
    ring
  obtain ⟨t, ht⟩ := hsqdiv
  refine ⟨t, ?_⟩
  rw [hN] at ht
  have ht' : 30 * (p : ℤ) * q - (31 * (p : ℤ) + 30) = (q : ℤ)^2 * t := by
    simpa using ht
  rw [← ht']
  ring
