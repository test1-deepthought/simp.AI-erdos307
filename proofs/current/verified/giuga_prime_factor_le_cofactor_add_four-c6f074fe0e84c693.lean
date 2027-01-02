import Mathlib

-- simp.AI include begin: giuga_prime_factor_sq_le sha256=ad77d816a566582c5e078deed9527e1e861bcc891303490ea34c886cc0c5ffce
theorem giuga_prime_factor_sq_le (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) (hp : p ∈ M.primeFactors) :
    p * p ≤ M + 4 * p := by
  have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsplit : M / p + ∑ q ∈ M.primeFactors.erase p, M / q = 2 * M - 4 := by
    rw [Finset.add_sum_erase (s := M.primeFactors) (f := fun q => M / q) hp, h]
  set rest := ∑ q ∈ M.primeFactors.erase p, M / q with hrest
  have hrestdvd : p ∣ rest := by
    apply Finset.dvd_sum
    intro q hq
    have hqm : q ∈ M.primeFactors := Finset.mem_of_mem_erase hq
    have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors hqm
    have hqdvd : q ∣ M := (Nat.mem_primeFactors.mp hqm).2.1
    have hne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hpP hqP).mpr (Ne.symm hne)
    have hmul : q * (M / q) = M := Nat.mul_div_cancel' hqdvd
    have h1 : p ∣ q * (M / q) := by
      rw [hmul]
      exact hpdvd
    exact hcop.dvd_of_dvd_mul_left h1
  have h4le : 4 ≤ 2 * M := by
    calc 4 = 2 * 2 := by norm_num
      _ ≤ 2 * M := Nat.mul_le_mul_left 2 hM
  have hadd : M / p + 4 + rest = 2 * M := by
    rw [Nat.add_right_comm (M / p) 4 rest, hsplit, Nat.sub_add_cancel h4le]
  have h4le' : 4 ≤ M / p + 4 := by
    rw [Nat.add_comm]
    exact Nat.le_add_right 4 (M / p)
  have hpos : 0 < M / p + 4 := lt_of_lt_of_le (by norm_num) h4le'
  have hdvd4 : p ∣ M / p + 4 := by
    have h2M : p ∣ 2 * M := by
      refine ⟨2 * (M / p), ?_⟩
      calc 2 * M = 2 * (p * (M / p)) := by rw [Nat.mul_div_cancel' hpdvd]
        _ = p * (2 * (M / p)) := by ring
    have hsum : p ∣ rest + (M / p + 4) := by
      rw [Nat.add_comm rest (M / p + 4), hadd]
      exact h2M
    exact (Nat.dvd_add_iff_right hrestdvd).mpr hsum
  have hle : p ≤ M / p + 4 := Nat.le_of_dvd hpos hdvd4
  have hmul : p * (M / p + 4) = M + 4 * p := by
    have h1 : p * (M / p) = M := Nat.mul_div_cancel' hpdvd
    rw [Nat.mul_add, h1]
    ring
  calc p * p ≤ p * (M / p + 4) := Nat.mul_le_mul_left p hle
    _ = M + 4 * p := hmul
-- simp.AI include end: giuga_prime_factor_sq_le

theorem giuga_prime_factor_le_cofactor_add_four (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) (hp : p ∈ M.primeFactors) :
    p ≤ M / p + 4 := by
  have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hsq_le := giuga_prime_factor_sq_le M p hM hsq h hp
  have hmul : p * (M / p) = M := Nat.mul_div_cancel' hpdvd
  have heq : M + 4 * p = p * (M / p + 4) := by
    rw [Nat.mul_add, hmul]
    ring
  have h2 : p * p ≤ p * (M / p + 4) := by
    rw [← heq]
    exact hsq_le
  exact Nat.le_of_mul_le_mul_left h2 hpP.pos
