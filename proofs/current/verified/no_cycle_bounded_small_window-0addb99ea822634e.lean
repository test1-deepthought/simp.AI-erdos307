set_option maxRecDepth 100000 in
theorem no_cycle_bounded_small_window : ¬ ∃ M N : ℕ, 2 ≤ M ∧ M ≤ 13 ∧ 2 ≤ N ∧ N ≤ 13 ∧ Squarefree M ∧ Squarefree N ∧ Nat.Coprime M N ∧ (∑ p ∈ M.primeFactors, M / p) = N ∧ (∑ q ∈ N.primeFactors, N / q) = M := by
  rintro ⟨M, N, hM2, hM13, hN2, hN13, hsqM, hsqN, hcop, hMN, hNM⟩
  have hprod : ∀ K : ℕ, Squarefree K → K = ∏ p ∈ K.primeFactors, p := by
    intro K hsq
    have hK : K ≠ 0 := hsq.ne_zero
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hK]
    apply Finset.prod_congr rfl
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ K := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
    simp
  have hsubP : M.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
    intro p hp
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hMpos : 0 < M := by omega
    have hple : p ≤ M := Nat.le_of_dvd hMpos hdvd
    have h2 : 2 ≤ p := hpr.two_le
    have h13 : p ≤ 13 := le_trans hple hM13
    interval_cases p <;> first | exact absurd hpr (by decide) | simp
  have hsubQ : N.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
    intro p hp
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hNpos : 0 < N := by omega
    have hple : p ≤ N := Nat.le_of_dvd hNpos hdvd
    have h2 : 2 ≤ p := hpr.two_le
    have h13 : p ≤ 13 := le_trans hple hN13
    interval_cases p <;> first | exact absurd hpr (by decide) | simp
  have hcheck : ∀ S ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ).powerset,
      ∀ T ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ).powerset,
      (∑ p ∈ S, (∏ q ∈ S, q) / p) = ∏ q ∈ T, q →
      (∑ p ∈ T, (∏ q ∈ T, q) / p) = ∏ q ∈ S, q → False := by
    decide
  have hMeq : M = ∏ p ∈ M.primeFactors, p := hprod M hsqM
  have hNeq : N = ∏ q ∈ N.primeFactors, q := hprod N hsqN
  have hS : (∑ p ∈ M.primeFactors, (∏ q ∈ M.primeFactors, q) / p) = ∏ q ∈ N.primeFactors, q := by
    rw [← hMeq, ← hNeq]
    exact hMN
  have hT : (∑ p ∈ N.primeFactors, (∏ q ∈ N.primeFactors, q) / p) = ∏ q ∈ M.primeFactors, q := by
    rw [← hNeq, ← hMeq]
    exact hNM
  have hSmem : M.primeFactors ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ).powerset := by
    rw [Finset.mem_powerset]; exact hsubP
  have hTmem : N.primeFactors ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ).powerset := by
    rw [Finset.mem_powerset]; exact hsubQ
  exact hcheck M.primeFactors hSmem N.primeFactors hTmem hS hT
