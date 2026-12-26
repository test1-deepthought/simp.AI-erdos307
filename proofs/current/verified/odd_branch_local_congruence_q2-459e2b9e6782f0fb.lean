import Mathlib

-- simp.AI include begin: cycle_congruence_mod_prime sha256=9b1f9d86aad36098d7b6d5120ad77813d09b27ec6cb4e5781580668b45da9c67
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

theorem cycle_congruence_mod_prime (M N p : ℕ) (hM : Squarefree M)
    (hMN : N = ∑ q ∈ M.primeFactors, M / q) (hp : p ∈ M.primeFactors) :
    N % p = (M / p) % p := by
  rw [hMN]
  exact sum_div_mod_prime_of_mem_primeFactors M p hM hp
-- simp.AI include end: cycle_congruence_mod_prime

theorem odd_branch_local_congruence_q2 (M q1 q2 r : ℕ) (hq1 : Nat.Prime q1)
    (hMsq : Squarefree M) (hM : M = q1 + q2) (hr : Nat.Prime r) (hrM : r ∣ M)
    (hNM : (∑ p ∈ M.primeFactors, M / p) = q1 * q2) :
    r ∣ q2 ^ 2 + M / r := by
  have hMne : M ≠ 0 := by
    intro h0
    rw [h0] at hNM
    simp at hNM
    have h2 : 2 ≤ q1 := hq1.two_le
    have : 0 < q1 * q2 := Nat.mul_pos (by omega) (by omega)
    omega
  have hmem : r ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrM, hMne⟩
  have hcong : (q1 * q2) % r = (M / r) % r :=
    cycle_congruence_mod_prime M (q1 * q2) r hMsq hNM.symm hmem
  have hzero : Nat.ModEq r (q2 * (q1 + q2)) 0 := by
    apply Nat.modEq_zero_iff_dvd.mpr
    have hdvd : r ∣ q2 * M := dvd_mul_of_dvd_right hrM q2
    rw [hM] at hdvd
    exact hdvd
  have hexp : q2 * (q1 + q2) = q1 * q2 + q2 ^ 2 := by ring
  rw [hexp] at hzero
  have hadd : Nat.ModEq r (q1 * q2 + q2 ^ 2) (M / r + q2 ^ 2) :=
    Nat.ModEq.add hcong (Nat.ModEq.refl (q2 ^ 2))
  have hfin : Nat.ModEq r (M / r + q2 ^ 2) 0 := (Nat.ModEq.symm hadd).trans hzero
  have hdvd : r ∣ M / r + q2 ^ 2 := Nat.modEq_zero_iff_dvd.mp hfin
  rwa [add_comm] at hdvd
