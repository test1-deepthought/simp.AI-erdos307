import Mathlib

-- square-weighted defect identity for the Giuga branch

-- simp.AI include begin: giuga_branch_local_congruence sha256=c0dd5fb13a7904d4c76e44190c9980d0768e9e7ceac6e1f62b41648f6ef0dd49
def Erdos307 : Prop :=
  ∃ P Q : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) ∧
    (∀ q ∈ Q, Nat.Prime q) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) *
    (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

-- simp.AI include begin: dvd_div_add_four_of_deriv_eq_two_mul_sub_four sha256=185f53dfa856e36891b512ad466b9732eb00a9e9f0d6178feb9a6fdc0146d5b4
-- assembly: include the congruence lemma first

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
theorem dvd_div_add_four_of_deriv_eq_two_mul_sub_four (M p : ℕ)
    (hsq : Squarefree M) (hp : p ∈ M.primeFactors) (hM2 : 2 ≤ M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : p ∣ M / p + 4 := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hpp.two_le
  have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have h4 : 4 ≤ 2 * M := by omega
  have h1 : (2 * M - 4) % p = (M / p) % p := by
    rw [← h]
    exact sum_div_mod_prime_of_mem_primeFactors M p hsq hp
  have h2M : (2 * M) % p = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hdvd 2)
  have h3 : (2 * M - 4 + 4) % p = 0 := by
    rw [Nat.sub_add_cancel h4]; exact h2M
  have step : (M / p + 4) % p = ((2 * M - 4) + 4) % p := by
    rw [Nat.add_mod (M / p) 4 p, Nat.add_mod (2 * M - 4) 4 p, h1]
  have hfin : (M / p + 4) % p = 0 := step.trans h3
  exact Nat.dvd_of_mod_eq_zero hfin
-- simp.AI include end: dvd_div_add_four_of_deriv_eq_two_mul_sub_four


theorem giuga_branch_local_congruence (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hp : p ∈ M.primeFactors)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    p ∣ M / p + 4 :=
  dvd_div_add_four_of_deriv_eq_two_mul_sub_four M p hsq hp hM h
-- duplicate declaration removed; the wrapper for giuga_branch_local_congruence remains below
-- simp.AI include end: giuga_branch_local_congruence

theorem giuga_branch_defect_square_weighted_sum (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∑ p ∈ M.primeFactors, p ^ 2 * ((M / p + 4) / p))
      = M.primeFactors.card * M + 4 * (∑ p ∈ M.primeFactors, p) := by
  have hdvd : ∀ p ∈ M.primeFactors, p ∣ (M / p + 4) :=
    fun p hp => giuga_branch_local_congruence M p hM hsq hp h
  have hterm : ∀ p ∈ M.primeFactors, p ^ 2 * ((M / p + 4) / p) = M + 4 * p := by
    intro p hp
    have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hpd2 : p * ((M / p + 4) / p) = M / p + 4 := by
      have h2 : (M / p + 4) / p * p = M / p + 4 := Nat.div_mul_cancel (hdvd p hp)
      rw [mul_comm, h2]
    have hsq2 : p ^ 2 * ((M / p + 4) / p) = p * (p * ((M / p + 4) / p)) := by ring
    rw [hsq2, hpd2]
    have hpm : p * (M / p) = M := by
      have h3 : M / p * p = M := Nat.div_mul_cancel hpM
      rw [mul_comm]; exact h3
    rw [mul_add, hpm]; ring
  calc ∑ p ∈ M.primeFactors, p ^ 2 * ((M / p + 4) / p)
      = ∑ p ∈ M.primeFactors, (M + 4 * p) := Finset.sum_congr rfl hterm
    _ = (∑ p ∈ M.primeFactors, M) + ∑ p ∈ M.primeFactors, 4 * p := Finset.sum_add_distrib
    _ = M.primeFactors.card * M + 4 * (∑ p ∈ M.primeFactors, p) := by
        rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
