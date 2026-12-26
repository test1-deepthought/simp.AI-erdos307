import Mathlib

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

-- simp.AI include begin: giuga_product_dvd_of_deriv_two_mul_sub_four sha256=3944a35323146fb70df9a98e08be3788f252fedf0d00c064b614df501ac75474
-- goal theorem follows the dependency include

-- simp.AI include begin: dvd_div_add_four_of_deriv_eq_two_mul_sub_four sha256=185f53dfa856e36891b512ad466b9732eb00a9e9f0d6178feb9a6fdc0146d5b4
-- assembly: include the congruence lemma first

-- simp.AI include begin: sum_div_mod_prime_of_mem_primeFactors sha256=4de54b1e9a0a95a59148384cb20b4aaed43e612e78ded8c829c3bea86fe0e3ff
theorem giuga_product_dvd_of_deriv_two_mul_sub_four (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (h : ∑ q ∈ M.primeFactors, M / q = 2 * M - 4) :
    M ∣ ∏ p ∈ M.primeFactors, (M / p + 4) := by
  have hprod : ∏ p ∈ M.primeFactors, p = M := Nat.prod_primeFactors_of_squarefree hsq
  have h1 : ∏ p ∈ M.primeFactors, p ∣ ∏ p ∈ M.primeFactors, (M / p + 4) :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => dvd_div_add_four_of_deriv_eq_two_mul_sub_four M p hsq hp hM h)
  rwa [hprod] at h1
-- simp.AI include end: giuga_product_dvd_of_deriv_two_mul_sub_four

-- simp.AI include begin: giuga_prod_cofactor_eq sha256=3a31bed990b0469508f9dc83bf97802b62794704eeaf443a3b1cb55909569dfb
theorem giuga_prod_cofactor_eq (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) :
    ∏ p ∈ M.primeFactors, (M / p) = M ^ (M.primeFactors.card - 1) := by
  have hprod : ∏ p ∈ M.primeFactors, p = M := Nat.prod_primeFactors_of_squarefree hsq
  have hne : M.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  have hc : 1 ≤ M.primeFactors.card := Finset.card_pos.mpr hne
  have hstep : ∏ p ∈ M.primeFactors, ((M / p) * p) = M ^ M.primeFactors.card := by
    rw [Finset.prod_congr rfl (fun p hp => Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp))]
    simp
  have hmul : (∏ p ∈ M.primeFactors, (M / p)) * M = M ^ M.primeFactors.card := by
    have h2 : (∏ p ∈ M.primeFactors, (M / p)) * M
        = (∏ p ∈ M.primeFactors, (M / p)) * (∏ p ∈ M.primeFactors, p) := by rw [hprod]
    rw [h2]
    exact (Finset.prod_mul_distrib).symm.trans hstep
  have hpow : M ^ M.primeFactors.card = M ^ (M.primeFactors.card - 1) * M := by
    conv_lhs => rw [show M.primeFactors.card = (M.primeFactors.card - 1) + 1 by omega]
    rw [Nat.pow_succ]
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) (by rw [hmul, hpow])
-- simp.AI include end: giuga_prod_cofactor_eq

theorem giuga_quotient_ge_two (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hcard : 20 ≤ M.primeFactors.card) (h : ∑ q ∈ M.primeFactors, M / q = 2 * M - 4) :
    2 ≤ (∏ p ∈ M.primeFactors, (M / p + 4)) / M := by
  have hdvd : M ∣ ∏ p ∈ M.primeFactors, (M / p + 4) :=
    giuga_product_dvd_of_deriv_two_mul_sub_four M hsq hM h
  obtain ⟨k, hk⟩ := hdvd
  have hcsq : M ^ 19 ≤ M ^ (M.primeFactors.card - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hgt : M < M ^ 19 := by
    have h18 : (2 : ℕ) ^ 18 ≤ M ^ 18 := Nat.pow_le_pow_left (by omega) 18
    have h2 : 2 ≤ M ^ 18 := le_trans (by norm_num) h18
    have hsplit : M ^ 19 = M ^ 18 * M := by
      rw [show (19 : ℕ) = 18 + 1 by norm_num, Nat.pow_succ]
    nlinarith
  have hprod_gt : M < ∏ p ∈ M.primeFactors, (M / p + 4) := by
    have hle : ∏ p ∈ M.primeFactors, (M / p) ≤ ∏ p ∈ M.primeFactors, (M / p + 4) :=
      Finset.prod_le_prod' (fun p hp => by omega)
    have heq := giuga_prod_cofactor_eq M hM hsq
    calc M < M ^ 19 := hgt
      _ ≤ M ^ (M.primeFactors.card - 1) := hcsq
      _ = ∏ p ∈ M.primeFactors, (M / p) := heq.symm
      _ ≤ ∏ p ∈ M.primeFactors, (M / p + 4) := hle
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hk
    omega
  have hk1 : k ≠ 1 := by
    intro h1
    rw [h1, Nat.mul_one] at hk
    omega
  have hk2 : 2 ≤ k := by omega
  rw [hk, Nat.mul_div_cancel_left k (by omega : 0 < M)]
  exact hk2
