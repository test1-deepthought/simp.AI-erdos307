-- giuga_branch_quotient_split: largest-prime cofactor quotient dichotomy

-- simp.AI include begin: giuga_largest_prime_exact_quotient sha256=8c6f0d0dfecf3d2c727f0bfecc84bdc50f8f07022fa561fd45dcb3014b64987e
theorem deriv_split_prime_factor (A p : ℕ) (hA : 2 ≤ A) (hsq : Squarefree A)
    (hp : p ∈ A.primeFactors) :
    (∑ q ∈ A.primeFactors, A / q)
      = A / p + p * (∑ t ∈ (A / p).primeFactors, (A / p) / t) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ A := (Nat.mem_primeFactors.mp hp).2.1
  have hAeq : A = p * (A / p) := (Nat.mul_div_cancel' hp_dvd).symm
  have hcop : Nat.Coprime p (A / p) := by
    rw [hp_prime.coprime_iff_not_dvd]
    intro hd
    have h2 : p * p ∣ A := by
      rw [hAeq]
      exact Nat.mul_dvd_mul_left p hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p) hp_prime h2
  have hq0 : A / p ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hAeq
    omega
  have hpf : A.primeFactors = {p} ∪ (A / p).primeFactors := by
    conv_lhs => rw [hAeq]
    rw [Nat.primeFactors_mul hp_prime.ne_zero hq0]
    rw [hp_prime.primeFactors]
  have hdisj : Disjoint ({p} : Finset ℕ) (A / p).primeFactors := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact (hp_prime.coprime_iff_not_dvd.mp hcop) (Nat.mem_primeFactors.mp hmem).2.1
  have hterm : ∀ q ∈ (A / p).primeFactors, A / q = p * ((A / p) / q) := by
    intro q hq
    have hle : q ∣ A / p := (Nat.mem_primeFactors.mp hq).2.1
    conv_lhs => rw [hAeq]
    exact Nat.mul_div_assoc p hle
  rw [hpf, Finset.sum_union hdisj, Finset.sum_congr rfl hterm, Finset.mul_sum]
  rw [Finset.sum_singleton]

theorem giuga_largest_prime_exact_quotient (M q : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hq : q ∈ M.primeFactors) (h : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    q * (2 * (M / q) - (∑ p ∈ (M / q).primeFactors, (M / q) / p)) = M / q + 4 := by
  have hdvd : q ∣ M := (Nat.mem_primeFactors.mp hq).2.1
  have haq : (M / q) * q = M := Nat.div_mul_cancel hdvd
  have hsplit := deriv_split_prime_factor M q hM hsq hq
  rw [h] at hsplit
  set S := ∑ p ∈ (M / q).primeFactors, (M / q) / p with hS
  have hsplit' : 2 * M - 4 = M / q + q * S := by rw [hS]; exact hsplit
  rw [Nat.mul_sub_left_distrib]
  have h2 : q * (2 * (M / q)) = 2 * M := by
    rw [show q * (2 * (M / q)) = 2 * ((M / q) * q) by ring, haq]
  rw [h2]
  have h2M : 2 * M = (M / q + 4) + q * S := by
    have h4 : 2 * M = (2 * M - 4) + 4 := by omega
    rw [h4, hsplit']
    ring
  have hle : q * S ≤ 2 * M := by rw [h2M]; exact Nat.le_add_left _ _
  rw [Nat.sub_eq_iff_eq_add hle]
  exact h2M
-- simp.AI include end: giuga_largest_prime_exact_quotient
theorem giuga_branch_quotient_split (M P : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hP : P ∈ M.primeFactors) (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    ((∑ q ∈ (M / P).primeFactors, (M / P) / q) = 2 * (M / P) - 1 ∧ M / P + 4 = P) ∨
    ((∑ q ∈ (M / P).primeFactors, (M / P) / q) ≤ 2 * (M / P) - 2 ∧
      P * (2 * (M / P) - (∑ q ∈ (M / P).primeFactors, (M / P) / q)) = M / P + 4) := by
  have hid := giuga_largest_prime_exact_quotient M P hM hsq hP hderiv
  have hne : 2 * (M / P) - (∑ q ∈ (M / P).primeFactors, (M / P) / q) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hid
    omega
  have hge : 1 ≤ 2 * (M / P) - (∑ q ∈ (M / P).primeFactors, (M / P) / q) :=
    Nat.one_le_iff_ne_zero.mpr hne
  by_cases h1 : 2 * (M / P) - (∑ q ∈ (M / P).primeFactors, (M / P) / q) = 1
  · left
    constructor
    · omega
    · rw [h1, mul_one] at hid
      exact hid.symm
  · right
    constructor
    · omega
    · exact hid
