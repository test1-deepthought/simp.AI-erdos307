import Mathlib

/-! ## Least-prime residue of the odd two-element branch

From the verified split `2*D(m) = q1*q2 - m` and the prime-factor congruence
`D(m) ≡ m/p (mod p)` at any prime `p | m`, the odd two-element branch forces
`q1*q2 - m ≡ 2*(m/p) (mod p)`.  This is the corrected residue constraint: the
unrestricted version is refuted by `not_odd_two_element_least_prime_of_half`. -/

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
theorem sum_div_mod_prime_of_mem_primeFactors (M p : ℕ) (hM : Squarefree M)
    (hp : p ∈ M.primeFactors) :
    (∑ q ∈ M.primeFactors, M / q) % p = (M / p) % p := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit := Finset.sum_erase_add M.primeFactors (fun q => M / q) hp
  have hdvd : p ∣ ∑ q ∈ M.primeFactors.erase p, M / q := by
    apply Finset.dvd_sum
    intro q hq
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ M.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hmul : M = q * (M / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hp_dvd_prod : p ∣ q * (M / q) := by
      rw [← hmul]
      exact hp_dvd
    rcases (hp_prime.dvd_mul.mp hp_dvd_prod) with hpq | hpq
    · exfalso
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hq_ne hpq_eq.symm
    · exact hpq
  obtain ⟨k, hk⟩ := hdvd
  have hsum_eq : (∑ q ∈ M.primeFactors, M / q) = M / p + p * k := by
    rw [← hsplit, hk, add_comm]
  rw [hsum_eq]
  exact Nat.add_mul_mod_self_left (M / p) p k
-- simp.AI include end: sum_div_mod_prime_of_mem_primeFactors

theorem odd_two_element_least_prime_residue (m q1 q2 p : ℕ) (hsqm : Squarefree m) (hp : p ∈ m.primeFactors) (hsplit : 2 * (∑ r ∈ m.primeFactors, m / r) = q1 * q2 - m) : q1 * q2 - m ≡ 2 * (m / p) [MOD p] := by
  have hm : (∑ r ∈ m.primeFactors, m / r) % p = (m / p) % p :=
    sum_div_mod_prime_of_mem_primeFactors m p hsqm hp
  have h1 : (∑ r ∈ m.primeFactors, m / r) ≡ (m / p) [MOD p] := hm
  rw [← hsplit]
  exact h1.mul_left 2
