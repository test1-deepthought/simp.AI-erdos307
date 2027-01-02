theorem giuga_branch_three_dvd_transformed (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (h3 : (3 : ℕ) ∈ M.primeFactors) :
    (3 * (∑ p ∈ (M / 3).primeFactors, (M / 3) / p) = 5 * (M / 3) - 4) ∧ M / 3 % 3 = 2 := by
  have h3dvd : 3 ∣ M := Nat.dvd_of_mem_primeFactors h3
  set m := M / 3 with hmdef
  have hM3m : 3 * m = M := Nat.mul_div_cancel' h3dvd
  have hm_dvd : m ∣ M := ⟨3, by rw [mul_comm, hM3m]⟩
  have hsqm : Squarefree m := hsq.squarefree_of_dvd hm_dvd
  have h3m : ¬ (3 ∣ m) := by
    rintro ⟨k, hk⟩
    have h9 : 3 * 3 ∣ M := by
      refine ⟨k, ?_⟩
      rw [← hM3m, hk]
      ring
    have hunit : IsUnit (3 : ℕ) := hsq 3 h9
    have h1 : (3 : ℕ) = 1 := by simpa using hunit
    omega
  have hm0 : m ≠ 0 := by omega
  have hm3mem : (3 : ℕ) ∉ m.primeFactors := by
    intro hmem
    exact h3m (Nat.dvd_of_mem_primeFactors hmem)
  have hpf3 : (3 : ℕ).primeFactors = {3} := by
    have h := Nat.primeFactors_prime_pow (k := 1) (p := 3) (by norm_num) (by norm_num)
    simpa using h
  have hpfM : M.primeFactors = insert 3 m.primeFactors := by
    rw [← hM3m, Nat.primeFactors_mul (by norm_num) hm0, hpf3]
    simp
  have hsplit : (∑ q ∈ M.primeFactors, M / q)
      = m + ∑ q ∈ m.primeFactors, M / q := by
    rw [hpfM, Finset.sum_insert hm3mem, ← hmdef]
  have hterm : ∀ q ∈ m.primeFactors, M / q = 3 * (m / q) := by
    intro q hq
    have hq_dvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    rw [← hM3m]
    exact Nat.mul_div_assoc 3 hq_dvd
  have hsum : (∑ q ∈ m.primeFactors, M / q)
      = 3 * ∑ q ∈ m.primeFactors, m / q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have hEq : 3 * (∑ p ∈ m.primeFactors, m / p) = 5 * m - 4 := by
    have h1 := hderiv
    rw [hsplit, hsum, ← hM3m] at h1
    omega
  constructor
  · exact hEq
  · have hdm := Nat.div_add_mod m 3
    have hlt := Nat.mod_lt m (by norm_num : (0:ℕ) < 3)
    have h5 : 5 * m = 3 * (∑ p ∈ m.primeFactors, m / p) + 4 := by omega
    omega
