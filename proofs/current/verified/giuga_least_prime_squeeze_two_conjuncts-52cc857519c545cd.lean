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

theorem giuga_least_prime_squeeze_two_conjuncts (M r : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hodd : Odd M) (hcard : 20 ≤ M.primeFactors.card) (hr : r ∈ M.primeFactors)
    (hrmin : ∀ q ∈ M.primeFactors, r ≤ q)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    r ^ 19 ≤ M / r ∧ r ∣ M / r + 4 := by
  have hpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  refine ⟨?_, dvd_div_add_four_of_deriv_eq_two_mul_sub_four M r hsq hr hM hderiv⟩
  set S := M.primeFactors with hS
  have hprod : ∏ x ∈ S, x = M := by
    rw [hS]
    exact Nat.prod_primeFactors_of_squarefree hsq
  have herase : r * ∏ x ∈ S.erase r, x = ∏ x ∈ S, x := by
    simpa using Finset.mul_prod_erase S (fun x : ℕ => x) hr
  have hMr : M / r = ∏ x ∈ S.erase r, x := by
    have hmul : M = r * ∏ x ∈ S.erase r, x := by rw [← hprod, ← herase]
    rw [hmul]
    exact Nat.mul_div_cancel_left _ hpr.pos
  have hk : 19 ≤ (S.erase r).card := by
    have h1 : (S.erase r).card = S.card - 1 := Finset.card_erase_of_mem hr
    have hcardS : 20 ≤ S.card := by rw [hS]; exact hcard
    omega
  have hpow : r ^ (S.erase r).card ≤ ∏ x ∈ S.erase r, x :=
    Finset.pow_card_le_prod (S.erase r) (fun x : ℕ => x) r (by
      intro x hx
      exact hrmin x (Finset.mem_of_mem_erase hx))
  have h19 : r ^ 19 ≤ r ^ (S.erase r).card := Nat.pow_le_pow_right hpr.pos hk
  calc r ^ 19 ≤ r ^ (S.erase r).card := h19
    _ ≤ ∏ x ∈ S.erase r, x := hpow
    _ = M / r := hMr.symm
