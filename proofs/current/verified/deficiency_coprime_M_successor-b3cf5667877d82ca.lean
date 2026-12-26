import Mathlib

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

theorem deficiency_coprime_M_successor (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) :
    Nat.Coprime M (∑ p ∈ M.primeFactors, M / p) := by
  set D := ∑ p ∈ M.primeFactors, M / p with hD
  have hM0 : M ≠ 0 := by omega
  have key : ∀ p, Nat.Prime p → p ∣ M → ¬ (p ∣ D) := by
    intro p hp hpM hpD
    have hpmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpM, hM0⟩
    have hmod : D % p = (M / p) % p := by
      rw [hD]; exact sum_div_mod_prime_of_mem_primeFactors M p hsq hpmem
    have hD0 : D % p = 0 := Nat.mod_eq_zero_of_dvd hpD
    have hpdiv : p ∣ M / p := by
      rw [Nat.dvd_iff_mod_eq_zero]; rw [← hmod]; exact hD0
    obtain ⟨k, hk⟩ := hpdiv
    have hMp : M = p * (M / p) := (Nat.mul_div_cancel' hpM).symm
    have hp2 : p * p ∣ M := by
      refine ⟨k, ?_⟩
      rw [hMp, hk]; ring
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp hp2
  have hg : Nat.gcd M D = 1 := by
    by_contra h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    exact key p hp (Nat.dvd_gcd_iff.mp hpd).1 (Nat.dvd_gcd_iff.mp hpd).2
  rw [Nat.Coprime, hD]
  exact hg
