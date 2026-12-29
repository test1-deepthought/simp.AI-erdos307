import Mathlib

theorem s1030_local_congruence (s : ℕ) (hsq : Squarefree s)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s)
    (p : ℕ) (hp : p ∈ s.primeFactors) :
    p ∣ 10 * (s / p) + 9 := by
  have pp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
  have hs0 : s ≠ 0 := by
    have hle : 0 ≤ ∑ q ∈ s.primeFactors, s / q := Nat.zero_le _
    omega
  have hsplit := Finset.add_sum_erase s.primeFactors (fun q => s / q) hp
  have hterms : ∀ q ∈ s.primeFactors.erase p, p ∣ s / q := by
    intro q hq
    have hqS : q ∈ s.primeFactors := Finset.mem_of_mem_erase hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have qprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hqS
    have qdvd : q ∣ s := Nat.dvd_of_mem_primeFactors hqS
    have hsq : s = q * (s / q) := (Nat.mul_div_cancel' qdvd).symm
    have hpdvd' : p ∣ q * (s / q) := by rw [← hsq]; exact hpdvd
    rcases pp.dvd_mul.mp hpdvd' with h | h
    · exfalso
      rcases qprime.eq_one_or_self_of_dvd p h with h1 | h2
      · exact pp.ne_one h1
      · exact hqp h2.symm
    · exact h
  have hsumdiv : p ∣ ∑ q ∈ s.primeFactors.erase p, s / q :=
    Finset.dvd_sum hterms
  have hd : p ∣ 10 * (∑ q ∈ s.primeFactors.erase p, s / q) :=
    dvd_mul_of_dvd_right hsumdiv 10
  have h23 : p ∣ 23 * s := dvd_mul_of_dvd_right hpdvd 23
  have hcd : 10 * (s / p) + 10 * (∑ q ∈ s.primeFactors.erase p, s / q) + 9 = 23 * s := by
    rw [← hsplit] at hB
    rw [Nat.mul_add] at hB
    omega
  have hc : 23 * s - 10 * (∑ q ∈ s.primeFactors.erase p, s / q) = 10 * (s / p) + 9 := by
    omega
  rw [← hc]
  exact Nat.dvd_sub h23 hd

theorem s1030_two_prime_coupling (s : ℕ) (hsq : Squarefree s)
    (hB : 10 * (∑ p ∈ s.primeFactors, s / p) + 9 = 23 * s)
    (p q : ℕ) (hp : p ∈ s.primeFactors) (hq : q ∈ s.primeFactors) (hne : p ≠ q) :
    p ∣ 10 * q * ((s / p) / q) + 9 := by
  have hloc := s1030_local_congruence s hsq hB p hp
  have hpdvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
  have hqdvd : q ∣ s := Nat.dvd_of_mem_primeFactors hq
  have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hsp : s = p * (s / p) := (Nat.mul_div_cancel' hpdvd).symm
  have hq_sp : q ∣ s / p := by
    have hq_p : q ∣ p * (s / p) := by rw [← hsp]; exact hqdvd
    rcases hqprime.dvd_mul.mp hq_p with h | h
    · exfalso
      rcases hpprime.eq_one_or_self_of_dvd q h with h1 | h2
      · exact hqprime.ne_one h1
      · exact hne h2.symm
    · exact h
  obtain ⟨m, hm⟩ := hq_sp
  have hmq : (q * m) / q = m := by
    exact Nat.mul_div_right m hqprime.pos
  have hloc' : p ∣ 10 * (q * m) + 9 := by
    rw [hm] at hloc
    exact hloc
  have heq : 10 * q * ((s / p) / q) + 9 = 10 * (q * m) + 9 := by
    rw [hm]
    simp only [hmq]
    ring
  rw [heq]
  exact hloc'