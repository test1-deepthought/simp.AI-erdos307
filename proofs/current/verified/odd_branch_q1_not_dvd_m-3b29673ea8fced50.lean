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

theorem odd_branch_q1_not_dvd_m (m q1 q2 : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m)
    (hq1 : Nat.Prime q1) (hodd1 : Odd q1)
    (hprod : q1 * q2 = m + 2 * (∑ s ∈ m.primeFactors, m / s)) :
    ¬ (q1 ∣ m) := by
  intro hdvd
  have hm0 : m ≠ 0 := by omega
  have hmem : q1 ∈ m.primeFactors := Nat.Prime.mem_primeFactors hq1 hdvd hm0
  have hcong := cycle_congruence_mod_prime m (∑ s ∈ m.primeFactors, m / s) q1 hsq rfl hmem
  have hq1_dvd_sum2 : q1 ∣ 2 * (∑ s ∈ m.primeFactors, m / s) := by
    have h1 : q1 ∣ m + 2 * (∑ s ∈ m.primeFactors, m / s) := by
      rw [← hprod]; exact dvd_mul_right q1 q2
    have h2 : q1 ∣ (m + 2 * (∑ s ∈ m.primeFactors, m / s)) - m :=
      Nat.dvd_sub h1 hdvd
    simpa using h2
  have hq1ne2 : q1 ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hodd1
    omega
  have hD : q1 ∣ (∑ s ∈ m.primeFactors, m / s) := by
    rcases (hq1.dvd_mul).mp hq1_dvd_sum2 with h | h
    · have hle : q1 ≤ 2 := Nat.le_of_dvd (by norm_num) h
      have hge : 2 ≤ q1 := hq1.two_le
      exact absurd (le_antisymm hle hge) hq1ne2
    · exact h
  have hDmod : (∑ s ∈ m.primeFactors, m / s) % q1 = 0 := Nat.mod_eq_zero_of_dvd hD
  have hmod : (m / q1) % q1 = 0 := by rw [← hcong]; exact hDmod
  have hdvd_div : q1 ∣ m / q1 := Nat.dvd_of_mod_eq_zero hmod
  have hsq_dvd : q1 * q1 ∣ m := by
    have hmul : q1 * (m / q1) = m := Nat.mul_div_cancel' hdvd
    rw [← hmul]
    exact mul_dvd_mul_left q1 hdvd_div
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq q1 hq1) hsq_dvd
