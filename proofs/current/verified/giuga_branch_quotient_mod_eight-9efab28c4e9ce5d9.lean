-- giuga branch quotient congruence mod 8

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

private lemma zmod8_odd_sq_one (n : ℕ) (h : Odd n) : (n : ZMod 8) ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := h
  have hk : Even (k * (k + 1)) := Nat.even_mul_succ_self k
  obtain ⟨j, hj⟩ := hk
  have hcast : ((k * (k + 1) : ℕ) : ZMod 8) = 2 * (j : ZMod 8) := by
    rw [hj]
    push_cast
    ring
  have hmain : (((2 * k + 1 : ℕ) : ZMod 8)) ^ 2 = 4 * ((k * (k + 1) : ℕ) : ZMod 8) + 1 := by
    push_cast
    ring
  rw [hmain, hcast]
  have hzero : (4 : ZMod 8) * (2 * (j : ZMod 8)) = 0 := by
    calc (4 : ZMod 8) * (2 * (j : ZMod 8)) = (8 : ZMod 8) * (j : ZMod 8) := by ring
      _ = 0 := by rw [show (8 : ZMod 8) = 0 from by decide]; ring
  rw [hzero]
  ring

private lemma zmod8_prod_add_four (s : Finset ℕ) (a : ℕ → ZMod 8) :
    (∏ i ∈ s, (a i + 4)) =
      (∏ i ∈ s, a i) + 4 * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      rw [ih]
      rw [Finset.erase_insert hx]
      have hsum : ∑ i ∈ s, ∏ j ∈ (insert x s).erase i, a j
          = a x * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hxi : x ≠ i := by
          intro h
          exact hx (h ▸ hi)
        rw [Finset.erase_insert_of_ne hxi]
        rw [Finset.prod_insert (by simp [Finset.mem_erase, hx])]
      rw [hsum, Finset.prod_insert hx]
      have hexpand : (a x + 4) * (∏ i ∈ s, a i + 4 * ∑ i ∈ s, ∏ j ∈ s.erase i, a j)
          = a x * ∏ i ∈ s, a i
              + 4 * (∏ i ∈ s, a i + a x * ∑ i ∈ s, ∏ j ∈ s.erase i, a j)
              + 16 * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
        ring
      rw [hexpand]
      have h16s : (16 : ZMod 8) * (∑ i ∈ s, ∏ j ∈ s.erase i, a j) = 0 := by
        rw [show (16 : ZMod 8) = 0 from by decide]
        ring
      rw [h16s, add_zero]

theorem giuga_branch_quotient_mod_eight (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    (∏ p ∈ M.primeFactors, (M / p + 4)) / M % 8 = 1 := by
  classical
  set S := M.primeFactors with hSdef
  set P := ∏ p ∈ S, (M / p + 4) with hPdef
  set Q := P / M with hQdef
  have hderivS : (∑ q ∈ S, M / q) = 2 * M - 4 := by
    rw [hSdef]; exact hderiv
  have hcardEven : Even S.card := by
    rw [hSdef]; exact giuga_branch_card_even M hM hodd hsq hderiv
  have hprodS : (∏ p ∈ S, p) = M := by
    rw [hSdef]; exact (prod_primeFactors_squarefree M hsq).symm
  have hmSq : ((M : ZMod 8)) ^ 2 = 1 := zmod8_odd_sq_one M hodd
  have hfactor : ∀ p ∈ S, ((M / p + 4 : ℕ) : ZMod 8) = (M : ZMod 8) * (p : ZMod 8) + 4 := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : Odd p := Odd.of_dvd_nat hodd hp_dvd
    have hpSq : ((p : ZMod 8)) ^ 2 = 1 := zmod8_odd_sq_one p hp_odd
    have hmul : p * (M / p) = M := Nat.mul_div_cancel' hp_dvd
    have hcast : (p : ZMod 8) * ((M / p : ℕ) : ZMod 8) = (M : ZMod 8) := by
      rw [← Nat.cast_mul, hmul]
    have hXeq : ((M / p : ℕ) : ZMod 8) = (M : ZMod 8) * (p : ZMod 8) := by
      calc ((M / p : ℕ) : ZMod 8)
          = ((p : ZMod 8)) ^ 2 * ((M / p : ℕ) : ZMod 8) := by rw [hpSq]; ring
          _ = (p : ZMod 8) * ((p : ZMod 8) * ((M / p : ℕ) : ZMod 8)) := by ring
          _ = (p : ZMod 8) * (M : ZMod 8) := by rw [hcast]
          _ = (M : ZMod 8) * (p : ZMod 8) := by ring
    push_cast
    rw [hXeq]
  have hexp : (P : ZMod 8)
      = (∏ p ∈ S, ((M : ZMod 8) * (p : ZMod 8)))
        + 4 * ∑ p ∈ S, ∏ q ∈ S.erase p, ((M : ZMod 8) * (q : ZMod 8)) := by
    have h1 : (P : ZMod 8) = ∏ p ∈ S, (((M / p + 4 : ℕ) : ZMod 8)) := by
      rw [hPdef]
      exact Nat.cast_prod (fun p => M / p + 4) S
    rw [h1]
    have h2 : (∏ p ∈ S, (((M / p + 4 : ℕ) : ZMod 8)))
        = ∏ p ∈ S, ((M : ZMod 8) * (p : ZMod 8) + 4) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact hfactor p hp
    rw [h2]
    exact zmod8_prod_add_four S (fun p => (M : ZMod 8) * (p : ZMod 8))
  have hpow : (M : ZMod 8) ^ S.card = 1 := by
    obtain ⟨k, hk⟩ := hcardEven
    rw [hk, ← two_mul k, pow_mul, hmSq, one_pow]
  have hterm1 : (∏ p ∈ S, ((M : ZMod 8) * (p : ZMod 8))) = (M : ZMod 8) := by
    calc (∏ p ∈ S, ((M : ZMod 8) * (p : ZMod 8)))
        = (M : ZMod 8) ^ S.card * (∏ p ∈ S, ((p : ℕ) : ZMod 8)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (M : ZMod 8) ^ S.card * (M : ZMod 8) := by
            rw [← Nat.cast_prod, hprodS]
      _ = (M : ZMod 8) := by rw [hpow]; ring
  have hprod_erase : ∀ p ∈ S, (∏ q ∈ S.erase p, q) = M / p := by
    intro p hp
    have hpe : p * (∏ q ∈ S.erase p, q) = M := by
      have hmul := Finset.mul_prod_erase S (fun x : ℕ => x) hp
      rw [hmul, hprodS]
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    have hdiv : (p * (∏ q ∈ S.erase p, q)) / p = M / p := by rw [hpe]
    rw [Nat.mul_div_cancel_left (∏ q ∈ S.erase p, q) hp_pos] at hdiv
    exact hdiv
  have hterm2_each : ∀ p ∈ S,
      (∏ q ∈ S.erase p, ((M : ZMod 8) * (q : ZMod 8)))
        = (M : ZMod 8) ^ (S.card - 1) * ((M / p : ℕ) : ZMod 8) := by
    intro p hp
    have hcard_erase : (S.erase p).card = S.card - 1 := Finset.card_erase_of_mem hp
    calc (∏ q ∈ S.erase p, ((M : ZMod 8) * (q : ZMod 8)))
        = (∏ q ∈ S.erase p, (M : ZMod 8)) * (∏ q ∈ S.erase p, ((q : ℕ) : ZMod 8)) := by
            rw [Finset.prod_mul_distrib]
      _ = (M : ZMod 8) ^ (S.card - 1) * (∏ q ∈ S.erase p, ((q : ℕ) : ZMod 8)) := by
            rw [Finset.prod_const, hcard_erase]
      _ = (M : ZMod 8) ^ (S.card - 1) * ((M / p : ℕ) : ZMod 8) := by
            rw [← Nat.cast_prod, hprod_erase p hp]
  have hT : (∑ p ∈ S, ∏ q ∈ S.erase p, ((M : ZMod 8) * (q : ZMod 8)))
      = (M : ZMod 8) ^ (S.card - 1) * ((2 * M - 4 : ℕ) : ZMod 8) := by
    calc (∑ p ∈ S, ∏ q ∈ S.erase p, ((M : ZMod 8) * (q : ZMod 8)))
        = ∑ p ∈ S, (M : ZMod 8) ^ (S.card - 1) * ((M / p : ℕ) : ZMod 8) := by
            apply Finset.sum_congr rfl
            intro p hp
            exact hterm2_each p hp
      _ = (M : ZMod 8) ^ (S.card - 1) * ∑ p ∈ S, ((M / p : ℕ) : ZMod 8) := by
            rw [Finset.mul_sum]
      _ = (M : ZMod 8) ^ (S.card - 1) * ((∑ p ∈ S, M / p : ℕ) : ZMod 8) := by
            rw [Nat.cast_sum]
      _ = (M : ZMod 8) ^ (S.card - 1) * ((2 * M - 4 : ℕ) : ZMod 8) := by
            rw [hderivS]
  have hsecond : (4 : ZMod 8) * (∑ p ∈ S, ∏ q ∈ S.erase p, ((M : ZMod 8) * (q : ZMod 8))) = 0 := by
    rw [hT]
    have hfour : (4 : ZMod 8) * ((2 * M - 4 : ℕ) : ZMod 8) = 0 := by
      have hnat : 4 * (2 * M - 4) = 8 * (M - 2) := by omega
      have hcast : ((4 * (2 * M - 4) : ℕ) : ZMod 8) = (4 : ZMod 8) * ((2 * M - 4 : ℕ) : ZMod 8) := by
        push_cast
        ring
      rw [← hcast, hnat, Nat.cast_mul]
      rw [show ((8 : ℕ) : ZMod 8) = 0 from by decide]
      ring
    calc (4 : ZMod 8) * ((M : ZMod 8) ^ (S.card - 1) * ((2 * M - 4 : ℕ) : ZMod 8))
        = (M : ZMod 8) ^ (S.card - 1) * ((4 : ZMod 8) * ((2 * M - 4 : ℕ) : ZMod 8)) := by ring
      _ = 0 := by rw [hfour, mul_zero]
  have hPcast : (P : ZMod 8) = (M : ZMod 8) := by
    rw [hexp, hterm1, hsecond, add_zero]
  have hdvd : M ∣ P := by
    rw [hPdef, hSdef]
    exact giuga_branch_product_dvd M hsq hM hderiv
  have hMQ : M * Q = P := by
    rw [hQdef]
    exact Nat.mul_div_cancel' hdvd
  have hMQcast : (M : ZMod 8) * (Q : ZMod 8) = (P : ZMod 8) := by
    rw [← Nat.cast_mul, hMQ]
  have hQcast : (Q : ZMod 8) = 1 := by
    have h1 : (M : ZMod 8) * (Q : ZMod 8) = (M : ZMod 8) := by
      rw [hMQcast, hPcast]
    calc (Q : ZMod 8)
        = ((M : ZMod 8)) ^ 2 * (Q : ZMod 8) := by rw [hmSq]; ring
        _ = (M : ZMod 8) * ((M : ZMod 8) * (Q : ZMod 8)) := by ring
        _ = (M : ZMod 8) * (M : ZMod 8) := by rw [h1]
        _ = 1 := by rw [← pow_two]; exact hmSq
  have hQmod : Q % 8 = 1 := by
    have hEq : (Q : ZMod 8) = ((1 : ℕ) : ZMod 8) := by
      rw [hQcast]
      norm_num
    have h := (ZMod.natCast_eq_natCast_iff' Q 1 8).mp hEq
    simpa using h
  exact hQmod
