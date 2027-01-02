-- giuga_t_one_dual_system: t = 1 arm dual system for the largest-prime cofactor

-- simp.AI include begin: giuga_branch_quotient_split sha256=40d23dea8538365b811a2068027e7106beda7a9f6d16d46e623a95d5db96248c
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
-- simp.AI include end: giuga_branch_quotient_split

theorem giuga_t_one_dual_system (M P : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hP : P ∈ M.primeFactors)
    (hsum : (∑ q ∈ (M / P).primeFactors, (M / P) / q) = 2 * (M / P) - 1) :
    2 ≤ M / P ∧ Odd (M / P) ∧ Squarefree (M / P) ∧ Nat.Prime P ∧
      M.primeFactors.card = (M / P).primeFactors.card + 1 ∧
      ∀ q ∈ (M / P).primeFactors, q ∣ (M / P) / q + 1 := by
  have hPprime : Nat.Prime P := (Nat.mem_primeFactors.mp hP).1
  have hPdvd : P ∣ M := (Nat.mem_primeFactors.mp hP).2.1
  have hMfac : M = P * (M / P) := (Nat.mul_div_cancel' hPdvd).symm
  have hcop : Nat.Coprime P (M / P) := by
    rw [hPprime.coprime_iff_not_dvd]
    intro hd
    have h2 : P * P ∣ M := by
      rw [hMfac]
      exact Nat.mul_dvd_mul_left P hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq P) hPprime h2
  have hm0 : M / P ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hMfac
    omega
  have hm1 : M / P ≠ 1 := by
    intro h
    rw [h, Nat.primeFactors_one, Finset.sum_empty] at hsum
    omega
  have hm2 : 2 ≤ M / P := by omega
  have hdvdm : M / P ∣ M := ⟨P, by rw [mul_comm]; exact hMfac⟩
  have hsqm : Squarefree (M / P) := Squarefree.squarefree_of_dvd hdvdm hsq
  have hoddm : Odd (M / P) := by
    have h : Odd (P * (M / P)) := by rw [← hMfac]; exact hodd
    exact (Nat.odd_mul.mp h).2
  have hpf : M.primeFactors = {P} ∪ (M / P).primeFactors := by
    conv_lhs => rw [hMfac]
    rw [Nat.primeFactors_mul hPprime.ne_zero hm0, hPprime.primeFactors]
  have hdisj : Disjoint ({P} : Finset ℕ) (M / P).primeFactors := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    exact (hPprime.coprime_iff_not_dvd.mp hcop) (Nat.mem_primeFactors.mp hmem).2.1
  have hcard : M.primeFactors.card = (M / P).primeFactors.card + 1 := by
    rw [hpf, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  have hcong : ∀ q ∈ (M / P).primeFactors, q ∣ (M / P) / q + 1 := by
    intro q hq
    have hqdvd : q ∣ M / P := (Nat.mem_primeFactors.mp hq).2.1
    set T : ℕ := ∑ t ∈ ((M / P) / q).primeFactors, ((M / P) / q) / t with hTdef
    have hS : (∑ t ∈ (M / P).primeFactors, (M / P) / t) = (M / P) / q + q * T := by
      rw [hTdef]
      exact deriv_split_prime_factor (M / P) q hm2 hsqm hq
    have hmain : (M / P) / q + q * T = 2 * (M / P) - 1 := by
      rw [← hS]
      exact hsum
    have hZ : 2 * ((M / P : ℕ) : ℤ) - 1 = (((M / P) / q : ℕ) : ℤ) + (q : ℤ) * (T : ℤ) := by
      have hcast : ((2 * (M / P) - 1 : ℕ) : ℤ) = 2 * ((M / P : ℕ) : ℤ) - 1 := by
        have h1 : 1 ≤ 2 * (M / P) := by omega
        rw [Nat.cast_sub h1]
        push_cast
        ring
      rw [← hcast, ← hmain]
      push_cast
      ring
    have hmq : ((M / P : ℕ) : ℤ) = (q : ℤ) * (((M / P) / q : ℕ) : ℤ) := by
      have hcast2 : (((M / P) / q) * q : ℕ) = M / P := Nat.div_mul_cancel hqdvd
      calc ((M / P : ℕ) : ℤ) = ((((M / P) / q) * q : ℕ) : ℤ) := by rw [hcast2]
        _ = (((M / P) / q : ℕ) : ℤ) * (q : ℤ) := by rw [Nat.cast_mul]
        _ = (q : ℤ) * (((M / P) / q : ℕ) : ℤ) := by rw [mul_comm]
    have hqT : (q : ℤ) * (T : ℤ)
        = 2 * (q : ℤ) * (((M / P) / q : ℕ) : ℤ) - 1 - (((M / P) / q : ℕ) : ℤ) := by
      rw [hmq] at hZ
      linarith [hZ]
    have hwit : (q : ℤ) * (2 * (((M / P) / q : ℕ) : ℤ) - (T : ℤ))
        = (((M / P) / q : ℕ) : ℤ) + 1 := by
      have hri : (q : ℤ) * (2 * (((M / P) / q : ℕ) : ℤ) - (T : ℤ))
          = 2 * ((q : ℤ) * (((M / P) / q : ℕ) : ℤ)) - (q : ℤ) * (T : ℤ) := by ring
      rw [hri, hqT]
      ring
    have hdivInt : (q : ℤ) ∣ ((((M / P) / q + 1 : ℕ) : ℤ)) := by
      refine ⟨2 * (((M / P) / q : ℕ) : ℤ) - (T : ℤ), ?_⟩
      push_cast
      exact hwit.symm
    exact Int.ofNat_dvd.mp hdivInt
  exact ⟨hm2, hoddm, hsqm, hPprime, hcard, hcong⟩
