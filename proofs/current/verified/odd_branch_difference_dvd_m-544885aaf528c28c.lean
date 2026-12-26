import Mathlib

/-! ## The odd branch forces gcd(m, q2 - q1) > 1

If additionally `gcd(m, q2 - q1) = 1`, then every prime `p | m` divides
`q2 + q1 = 2m`; this is the divisibility content of the symmetric congruence. -/

-- simp.AI include begin: odd_branch_symmetric_congruence sha256=47803ae5f99cda48705be3bc00e13f44ac967ceb689949e79bc25778db501fb0
/-! ## Symmetric coefficient-2 congruence of the odd two-element branch

For odd prime p | m with q1+q2 = 2m and q1*q2 = m + 2*D(m), both
p | q2^2 + 2*(m/p) and p | q1^2 + 2*(m/p) hold; subtracting yields
p | (q2 - q1) * (q2 + q1). -/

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

-- simp.AI include begin: odd_branch_local_congruence_two sha256=32a8ff8a0cbfc183f9ed34771914d78556d99d35286ef5f45e7fa02cf023986b
/-! ## Local congruence in the odd two-element branch (coefficient 2)

With `M = q1 + q2 = 2m` (m odd squarefree) and the split `q1*q2 = m + 2*D(m)`,
every prime `p | m` divides `q2^2 + 2*(m/p)`.  This is the odd-branch analogue of
the Giuga congruence `p | M/p + 4` of the even branch. -/

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
theorem odd_branch_local_congruence_two (m q1 q2 p : ℕ) (hsqm : Squarefree m) (hp : p ∈ m.primeFactors) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) : p ∣ q2 ^ 2 + 2 * (m / p) := by
  have hD : (∑ r ∈ m.primeFactors, m / r) % p = (m / p) % p :=
    sum_div_mod_prime_of_mem_primeFactors m p hsqm hp
  have hc1 : (∑ r ∈ m.primeFactors, m / r) ≡ (m / p) [MOD p] := hD
  have hc2 : 2 * (∑ r ∈ m.primeFactors, m / r) ≡ 2 * (m / p) [MOD p] := hc1.mul_left 2
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hm0 : m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpm
  have hqm : q1 * q2 ≡ 2 * (m / p) [MOD p] := by
    rw [hsplit]
    have h := Nat.ModEq.add hm0 hc2
    simpa using h
  have hsum0 : q2 ^ 2 + q1 * q2 ≡ 0 [MOD p] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    have hp2m : p ∣ 2 * m := dvd_mul_of_dvd_right hpm 2
    have hpqs : p ∣ q2 * (q1 + q2) := by
      rw [hMfac]
      exact dvd_mul_of_dvd_right hp2m q2
    have heq : q2 * (q1 + q2) = q2 ^ 2 + q1 * q2 := by ring
    rwa [heq] at hpqs
  have hfinal : q2 ^ 2 + 2 * (m / p) ≡ 0 [MOD p] := by
    have h1 : q2 ^ 2 + 2 * (m / p) ≡ q2 ^ 2 + q1 * q2 [MOD p] :=
      Nat.ModEq.add_left (q2 ^ 2) hqm.symm
    exact h1.trans hsum0
  exact Nat.modEq_zero_iff_dvd.mp hfinal
-- simp.AI include end: odd_branch_local_congruence_two

theorem odd_branch_symmetric_congruence (m q1 q2 : ℕ) (hsqm : Squarefree m) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) (p : ℕ) (hp : p ∈ m.primeFactors) (hodd : Odd p) : p ∣ (q2 - q1) * (q2 + q1) := by
  have h1 : p ∣ q2 ^ 2 + 2 * (m / p) :=
    odd_branch_local_congruence_two m q1 q2 p hsqm hp hMfac hsplit
  have hMfac' : q2 + q1 = 2 * m := by omega
  have hsplit' : q2 * q1 = m + 2 * (∑ r ∈ m.primeFactors, m / r) := by
    rw [mul_comm]; exact hsplit
  have h2 : p ∣ q1 ^ 2 + 2 * (m / p) :=
    odd_branch_local_congruence_two m q2 q1 p hsqm hp hMfac' hsplit'
  by_cases hle : q1 ≤ q2
  · have hd : p ∣ (q2 ^ 2 + 2 * (m / p)) - (q1 ^ 2 + 2 * (m / p)) := Nat.dvd_sub h1 h2
    have heq2 : (q2 - q1) * (q2 + q1) = q2 ^ 2 - q1 ^ 2 := by
      have hA : (q2 - q1) * (q2 + q1) = (q2 - q1) * q2 + (q2 - q1) * q1 := by ring
      have hB : (q2 - q1) * q2 = q2 ^ 2 - q1 * q2 := by
        rw [Nat.sub_mul]; ring
      have hC : (q2 - q1) * q1 = q2 * q1 - q1 ^ 2 := by
        rw [Nat.sub_mul]; ring
      have hD : q1 * q2 ≤ q2 ^ 2 := by
        have := Nat.mul_le_mul_right q2 hle
        simpa [sq] using this
      have hE : q1 ^ 2 ≤ q2 * q1 := by
        have := Nat.mul_le_mul_right q1 hle
        simpa [sq] using this
      have hcomm : q1 * q2 = q2 * q1 := by ring
      rw [hA, hB, hC]
      omega
    have heq : (q2 ^ 2 + 2 * (m / p)) - (q1 ^ 2 + 2 * (m / p)) = q2 ^ 2 - q1 ^ 2 := by omega
    rw [heq2, ← heq]
    exact hd
  · have hz : q2 - q1 = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [hz]
-- simp.AI include end: odd_branch_symmetric_congruence

theorem odd_branch_difference_dvd_m (m q1 q2 : ℕ) (hsqm : Squarefree m) (hMfac : q1 + q2 = 2 * m) (hsplit : q1 * q2 = m + 2 * (∑ r ∈ m.primeFactors, m / r)) (hcop : Nat.Coprime m (q2 - q1)) (p : ℕ) (hp : p ∈ m.primeFactors) (hodd : Odd p) : p ∣ q2 + q1 := by
  have hsym : p ∣ (q2 - q1) * (q2 + q1) :=
    odd_branch_symmetric_congruence m q1 q2 hsqm hMfac hsplit p hp hodd
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hndvd : ¬ p ∣ (q2 - q1) := by
    intro h
    have hg : p ∣ Nat.gcd m (q2 - q1) := Nat.dvd_gcd hpm h
    rw [hcop.gcd_eq_one] at hg
    exact hpprime.not_dvd_one hg
  exact (hpprime.dvd_mul.mp hsym).resolve_left hndvd
