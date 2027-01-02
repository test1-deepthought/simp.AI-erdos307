-- giuga quotient mod four

-- simp.AI include begin: prod_cofactor_eq_pow sha256=e204763dd8f639f0f25bee8691efd0830a42dd8838959a4fc3a316896616b1b9
theorem prod_cofactor_eq_pow (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M) :
    (∏ p ∈ M.primeFactors, M / p) = M ^ (M.primeFactors.card - 1) := by
  classical
  have hM0 : M ≠ 0 := by omega
  have hprod : (∏ p ∈ M.primeFactors, p) = M := by
    calc (∏ p ∈ M.primeFactors, p) = ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
          exact Finset.prod_congr rfl (fun p hp => by
            rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp), pow_one])
      _ = M := (Nat.prod_primeFactors_pow_factorization hM0).symm
  have hcast : ((∏ p ∈ M.primeFactors, M / p : ℕ) : ℚ) =
      ((M ^ (M.primeFactors.card - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    have hterm : ∀ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) = (M : ℚ) / (p : ℚ) := by
      intro p hp
      exact Nat.cast_div (Nat.dvd_of_mem_primeFactors hp) (by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity)
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    rw [Finset.prod_const, ← Nat.cast_prod, hprod, Nat.cast_pow]
    have hk : 1 ≤ M.primeFactors.card := by
      by_contra hcon
      push_neg at hcon
      have hzero : M.primeFactors.card = 0 := by omega
      have hempty : M.primeFactors = ∅ := Finset.card_eq_zero.mp hzero
      rw [hempty] at hprod
      simp at hprod
      omega
    have heqpow : (M : ℚ) ^ M.primeFactors.card =
        (M : ℚ) ^ (M.primeFactors.card - 1) * (M : ℚ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hne : (M : ℚ) ≠ 0 := by exact_mod_cast hM0
    rw [heqpow, mul_div_cancel_right₀ _ hne]
  exact_mod_cast hcast
-- simp.AI include end: prod_cofactor_eq_pow

-- simp.AI include begin: giuga_branch_card_even sha256=aef757b4afd2316c3b9e33be9bb3cd58fde9de39a6741ad4b804fb318fd05d1c
private lemma sum_mod_two_map_aux (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ x ∈ s, f x % 2 = 1) :
    (∑ x ∈ s, f x) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : f a % 2 = 1 := h a (Finset.mem_insert_self a s)
      have hs : ∀ x ∈ s, f x % 2 = 1 := fun x hx => h x (Finset.mem_insert_of_mem hx)
      have h2 : (∑ x ∈ s, f x) % 2 = s.card % 2 := ih hs
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      omega

theorem giuga_branch_card_even (M : ℕ) (hM : 2 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    Even M.primeFactors.card := by
  have hterm : ∀ p ∈ M.primeFactors, (fun q : ℕ => M / q) p % 2 = 1 := by
    intro p hp
    rw [← Nat.odd_iff]
    exact Odd.of_dvd_nat hodd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
  have haux := sum_mod_two_map_aux M.primeFactors (fun q : ℕ => M / q) hterm
  have hrhs : (2 * M - 4) % 2 = 0 := by
    have h2 : 2 * M - 4 = 2 * (M - 2) := by omega
    rw [h2, Nat.mul_mod_right]
  rw [Nat.even_iff]
  have key := haux
  rw [h, hrhs] at key
  exact key.symm
-- simp.AI include end: giuga_branch_card_even

-- simp.AI include begin: giuga_branch_product_dvd sha256=8c6bcc80ae2c955681286df2ceeb498b5c34652e26812efa992766fc1483336b
-- simp.AI include begin: giuga_prime_dvd_cofactor_add_four sha256=132ba86bff4cebf54a85569c5ce730c58ee5344b09b1d443e92a150a4fbf10b9
-- simp.AI include begin: giuga_prime_dvd_cofactor_plus_four sha256=1f6675da84e018afe6f25f53a8c3b65f0ff0aa2d96d7897e28c929fef098c005
theorem giuga_prime_dvd_cofactor_plus_four (M p : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M)
    (hp : p ∈ M.primeFactors)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    p ∣ (M / p + 4) := by
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hMxp : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
  set T := ∑ q ∈ M.primeFactors.erase p, M / q with hTdef
  have hsplit : M / p + T = 2 * M - 4 := by
    rw [hTdef]
    rw [Finset.add_sum_erase M.primeFactors (fun q => M / q) hp]
    exact h
  have hT_dvd : p ∣ T := by
    rw [hTdef]
    apply Finset.dvd_sum
    intro q hq
    have hqmem : q ∈ M.primeFactors := Finset.mem_of_mem_erase hq
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hqmem).1
    have hq_dvd : q ∣ M := (Nat.mem_primeFactors.mp hqmem).2.1
    have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hcop : Nat.Coprime q p := (Nat.coprime_primes hq_prime hp_prime).mpr hqne
    have hqX : q ∣ M / p := by
      have hmul : q ∣ p * (M / p) := by rw [hMxp]; exact hq_dvd
      exact hcop.dvd_of_dvd_mul_left hmul
    refine ⟨(M / p) / q, ?_⟩
    conv_lhs => rw [← hMxp]
    exact Nat.mul_div_assoc p hqX
  have hp_2M : p ∣ 2 * M := by
    obtain ⟨k, hk⟩ := hp_dvd
    exact ⟨2 * k, by rw [hk]; ring⟩
  have hsub : p ∣ (2 * M - T) := Nat.dvd_sub hp_2M hT_dvd
  have h4 : 2 * M - 4 + 4 = 2 * M := Nat.sub_add_cancel (show 4 ≤ 2 * M by omega)
  have haT : (M / p + 4) + T = 2 * M := by
    calc (M / p + 4) + T = (M / p + T) + 4 := by ring
      _ = (2 * M - 4) + 4 := by rw [hsplit]
      _ = 2 * M := h4
  have heq2 : M / p + 4 = 2 * M - T := by
    rw [← haT, Nat.add_sub_cancel_right]
  rw [heq2]
  exact hsub
-- simp.AI include end: giuga_prime_dvd_cofactor_plus_four

theorem giuga_prime_dvd_cofactor_add_four (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    ∀ p ∈ M.primeFactors, p ∣ (M / p + 4) := by
  intro p hp
  exact giuga_prime_dvd_cofactor_plus_four M p hM hsq hp hderiv
-- simp.AI include end: giuga_prime_dvd_cofactor_add_four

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

theorem giuga_branch_product_dvd (M : ℕ) (hsq : Squarefree M) (hM : 2 ≤ M)
    (hderiv : (∑ p ∈ M.primeFactors, M / p) = 2 * M - 4) :
    M ∣ ∏ p ∈ M.primeFactors, (M / p + 4) := by
  have hdiv : (∏ p ∈ M.primeFactors, p) ∣ ∏ p ∈ M.primeFactors, (M / p + 4) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    exact giuga_prime_dvd_cofactor_add_four M hsq hM hderiv p hp
  rw [← prod_primeFactors_squarefree M hsq] at hdiv
  exact hdiv
-- simp.AI include end: giuga_branch_product_dvd

-- simp.AI include begin: odd_sq_mod_four sha256=3df2125b9c7fb8842f5fa4f6a9608939d32e1b8b1ca73c570d7c40c9ceffd02c
theorem odd_sq_mod_four (q : ℕ) (hq : Odd q) : q ^ 2 % 4 = 1 := by
  rcases hq with ⟨k, hk⟩
  rw [hk]
  have hk2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [hk2]
  omega
-- simp.AI include end: odd_sq_mod_four
theorem giuga_branch_quotient_mod_four (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hcard : 20 ≤ M.primeFactors.card)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∏ p ∈ M.primeFactors, (M / p + 4)) / M % 4 = 1 := by
  classical
  have hdiv : M ∣ ∏ p ∈ M.primeFactors, (M / p + 4) :=
    giuga_branch_product_dvd M hsq hM hderiv
  have hmul : (∏ p ∈ M.primeFactors, (M / p + 4)) / M * M =
      ∏ p ∈ M.primeFactors, (M / p + 4) := Nat.div_mul_cancel hdiv
  have hA : Nat.ModEq 4 (∏ p ∈ M.primeFactors, (M / p + 4))
      (∏ p ∈ M.primeFactors, M / p) := by
    apply Nat.ModEq.prod
    intro p hp
    show (M / p + 4) % 4 = (M / p) % 4
    exact Nat.add_mod_right (M / p) 4
  have hB : Nat.ModEq 4 (∏ p ∈ M.primeFactors, M / p)
      (M ^ (M.primeFactors.card - 1)) := by
    rw [prod_cofactor_eq_pow M hsq hM]
  have hM2 : Nat.ModEq 4 (M * M) 1 := by
    have h := odd_sq_mod_four M hodd
    show (M * M) % 4 = 1 % 4
    rw [show M * M = M ^ 2 by ring]
    rw [h]
  have heven : Even M.primeFactors.card := giuga_branch_card_even M hM hodd hsq hderiv
  obtain ⟨t, ht⟩ := heven
  have hkpos : 1 ≤ M.primeFactors.card := by omega
  have hMt_odd : Odd (M ^ t) := hodd.pow
  have hMt_sq : (M ^ t) ^ 2 % 4 = 1 := odd_sq_mod_four (M ^ t) hMt_odd
  have hMk : Nat.ModEq 4 (M ^ M.primeFactors.card) 1 := by
    have heq : M ^ M.primeFactors.card = (M ^ t) ^ 2 := by
      rw [ht, pow_add, pow_two]
    show (M ^ M.primeFactors.card) % 4 = 1 % 4
    rw [heq, hMt_sq]
  have hMkmul : M ^ (M.primeFactors.card - 1) * M = M ^ M.primeFactors.card := by
    rw [← pow_succ, Nat.sub_add_cancel hkpos]
  have h1 : Nat.ModEq 4 (M ^ (M.primeFactors.card - 1) * M) 1 := by
    rw [hMkmul]; exact hMk
  have h2 : Nat.ModEq 4 ((M ^ (M.primeFactors.card - 1) * M) * M) M := by
    have h := Nat.ModEq.mul h1 (Nat.ModEq.refl (n := 4) M)
    simpa using h
  have h3 : Nat.ModEq 4 (M ^ (M.primeFactors.card - 1))
      ((M ^ (M.primeFactors.card - 1) * M) * M) := by
    have h := Nat.ModEq.mul (Nat.ModEq.refl (n := 4) (M ^ (M.primeFactors.card - 1))) hM2
    have h' : Nat.ModEq 4 (M ^ (M.primeFactors.card - 1) * (M * M))
        (M ^ (M.primeFactors.card - 1)) := by
      simpa using h
    have heq : M ^ (M.primeFactors.card - 1) * (M * M) =
        (M ^ (M.primeFactors.card - 1) * M) * M := by ring
    rw [heq] at h'
    exact h'.symm
  have hC : Nat.ModEq 4 (M ^ (M.primeFactors.card - 1)) M := h3.trans h2
  have hN : Nat.ModEq 4 (∏ p ∈ M.primeFactors, (M / p + 4)) M :=
    (hA.trans hB).trans hC
  have hQ : Nat.ModEq 4
      ((∏ p ∈ M.primeFactors, (M / p + 4)) / M * M) M := by
    rwa [hmul]
  have hQ2 : Nat.ModEq 4
      (((∏ p ∈ M.primeFactors, (M / p + 4)) / M * M) * M) (M * M) :=
    Nat.ModEq.mul hQ (Nat.ModEq.refl (n := 4) M)
  have hQleft : Nat.ModEq 4 ((∏ p ∈ M.primeFactors, (M / p + 4)) / M)
      (((∏ p ∈ M.primeFactors, (M / p + 4)) / M * M) * M) := by
    have h := Nat.ModEq.mul
      (Nat.ModEq.refl (n := 4) ((∏ p ∈ M.primeFactors, (M / p + 4)) / M)) hM2
    have h' : Nat.ModEq 4
        ((∏ p ∈ M.primeFactors, (M / p + 4)) / M * (M * M))
        ((∏ p ∈ M.primeFactors, (M / p + 4)) / M) := by
      simpa using h
    have heq : (∏ p ∈ M.primeFactors, (M / p + 4)) / M * (M * M) =
        ((∏ p ∈ M.primeFactors, (M / p + 4)) / M * M) * M := by ring
    rw [heq] at h'
    exact h'.symm
  have hQright : Nat.ModEq 4
      (((∏ p ∈ M.primeFactors, (M / p + 4)) / M * M) * M) 1 :=
    hQ2.trans hM2
  have hfinal : Nat.ModEq 4
      ((∏ p ∈ M.primeFactors, (M / p + 4)) / M) 1 :=
    hQleft.trans hQright
  have hmod := hfinal
  unfold Nat.ModEq at hmod
  rw [show (1 : ℕ) % 4 = 1 by norm_num] at hmod
  exact hmod
