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

-- simp.AI include begin: prod_primeFactors_squarefree sha256=3065a8ee64650a62916df69a7ba5042d633d1366d3528e631ff927b811a8886a
theorem prod_primeFactors_squarefree (N : ℕ) (hsq : Squarefree N) : N = ∏ p ∈ N.primeFactors, p := by
  have hN : N ≠ 0 := hsq.ne_zero
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hsq hpprime hpdvd]
  simp
-- simp.AI include end: prod_primeFactors_squarefree

theorem giuga_branch_pin_cofactor_congruence
    (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hforced : ∀ q, q ∈ (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) → q ∈ M.primeFactors)
    (p : ℕ) (hp : p ∈ (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)) :
    p ∣ ((((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id) / p) *
        (M / (((Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2)).prod id)) + 4 := by
  set S : Finset ℕ := (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) with hS
  set W : ℕ := S.prod id with hW
  have hpS : p ∈ S := hp
  have hpprime : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
  have hppos : 0 < p := hpprime.pos
  have hsub : S ⊆ M.primeFactors := by
    intro q hq
    have hq' : q ∈ (Finset.range 9101).filter (fun q => Nat.Prime q ∧ q ≠ 2) := by
      rw [hS] at hq
      exact hq
    exact hforced q hq'
  have hWdvd : W ∣ M := by
    have h1 : W ∣ ∏ q ∈ M.primeFactors, q := by
      rw [hW]
      exact Finset.prod_dvd_prod_of_subset S M.primeFactors id hsub
    rw [prod_primeFactors_squarefree M hsq]
    exact h1
  have hM_eq : M = W * (M / W) := (Nat.mul_div_cancel' hWdvd).symm
  have hpdivW : p ∣ W := by
    rw [hW]
    exact Finset.dvd_prod_of_mem id hpS
  have hWsplit : W = p * (W / p) := (Nat.mul_div_cancel' hpdivW).symm
  have hMp : M / p = (W / p) * (M / W) := by
    have hMfac : M = p * ((W / p) * (M / W)) := by
      calc
        M = W * (M / W) := hM_eq
        _ = (p * (W / p)) * (M / W) := by rw [← hWsplit]
        _ = p * ((W / p) * (M / W)) := by ring
    conv_lhs => rw [hMfac]
    exact Nat.mul_div_cancel_left ((W / p) * (M / W)) hppos
  have hpM : p ∈ M.primeFactors := hforced p (by simpa [hS] using hpS)
  have hdvd := dvd_div_add_four_of_deriv_eq_two_mul_sub_four M p hsq hpM hM h
  rw [hMp] at hdvd
  exact hdvd
