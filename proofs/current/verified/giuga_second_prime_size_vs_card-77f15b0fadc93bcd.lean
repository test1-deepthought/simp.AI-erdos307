import Mathlib

-- simp.AI include begin: giuga_second_prime_pow_le sha256=95d9218258ee6ab23de447ada434c92547027b02755c0087a08febcd76c99435
-- simp.AI include begin: pow_card_le_prod_aux sha256=65b525561560a5caba025fe17b72b28672e50b477b3f778659ea15989b528048
theorem pow_card_le_prod_aux (s : Finset ℕ) (a : ℕ) (hs : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, pow_succ']
      have hxle : a ≤ x := hs x (Finset.mem_insert_self x s)
      have hs' : ∀ y ∈ s, a ≤ y := fun y hy => hs y (Finset.mem_insert_of_mem hy)
      calc a * a ^ s.card ≤ x * ∏ y ∈ s, y := Nat.mul_le_mul hxle (ih hs')
-- simp.AI include end: pow_card_le_prod_aux

theorem giuga_second_prime_pow_le (M r p : ℕ) (hsq : Squarefree M)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    p ^ (M.primeFactors.card - 1) ≤ M / r := by
  have hs : ∀ q ∈ M.primeFactors.erase r, p ≤ q := by
    intro q hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact hsecond q hmem hne
  have hpow : p ^ (M.primeFactors.erase r).card ≤ ∏ q ∈ M.primeFactors.erase r, q :=
    pow_card_le_prod_aux (M.primeFactors.erase r) p hs
  have hcard : (M.primeFactors.erase r).card = M.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hr
  rw [hcard] at hpow
  have hprod : r * ∏ q ∈ M.primeFactors.erase r, q = M := by
    have h := Finset.mul_prod_erase M.primeFactors (fun q => q) hr
    exact h.trans (Nat.prod_primeFactors_of_squarefree hsq)
  have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  have hrM : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hdivmul : M / r * r = M := Nat.div_mul_cancel hrM
  have hprodcomm : (∏ q ∈ M.primeFactors.erase r, q) * r = M := by
    rw [mul_comm, hprod]
  have hdiv : M / r = ∏ q ∈ M.primeFactors.erase r, q :=
    Nat.eq_of_mul_eq_mul_right hrpos (by rw [hdivmul, hprodcomm])
  rw [hdiv]
  exact hpow
-- simp.AI include end: giuga_second_prime_pow_le

-- simp.AI include begin: giuga_second_prime_three_quarter_card sha256=1cbbc8e757ce97aa47c0b592cad4ccfa7bd54ad0acc5bd815f491b9f80dd9e3c
theorem giuga_branch_second_prime_bound (M r p : ℕ) (hM : 2 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    5 * M - 12 ≤ 3 * (M.primeFactors.card - 1) * (M / p) := by
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  have hrne2 : r ≠ 2 := by
    intro h2
    subst h2
    have hd : 2 ∣ M := Nat.dvd_of_mem_primeFactors hr
    have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hone : M % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hr3 : 3 ≤ r := by have := hrprime.two_le; omega
  have hsplit : (∑ q ∈ M.primeFactors, M / q)
      = M / r + ∑ q ∈ M.primeFactors.erase r, M / q := by
    have h := Finset.add_sum_erase M.primeFactors (fun q => M / q) hr
    exact h.symm
  have hsum : ∑ q ∈ M.primeFactors.erase r, M / q
      ≤ (M.primeFactors.card - 1) * (M / p) := by
    calc ∑ q ∈ M.primeFactors.erase r, M / q
        ≤ ∑ q ∈ M.primeFactors.erase r, M / p := by
          refine Finset.sum_le_sum ?_
          intro q hq
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
          exact Nat.div_le_div_left (hsecond q hmem hne) hp0
      _ = (M.primeFactors.card - 1) * (M / p) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hr, smul_eq_mul]
  have hMr : M / r ≤ M / 3 := Nat.div_le_div_left hr3 (by norm_num)
  have hle : 2 * M - 4 ≤ M / 3 + (M.primeFactors.card - 1) * (M / p) := by
    rw [← hderiv, hsplit]
    exact add_le_add hMr hsum
  have h3M : 3 * (M / 3) ≤ M := Nat.mul_div_le M 3
  have hgoal : 5 * M - 12 ≤ 3 * ((M.primeFactors.card - 1) * (M / p)) := by omega
  rw [Nat.mul_assoc]
  exact hgoal

theorem giuga_second_prime_three_quarter_card (M r p : ℕ) (hM : 12 ≤ M) (hodd : Odd M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    4 * p ≤ 3 * (M.primeFactors.card - 1) := by
  have hb := giuga_branch_second_prime_bound M r p (by omega) hodd hderiv hr hp hsecond
  have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hdiv : M / p * p = M := Nat.div_mul_cancel hpM
  have h1 : (5 * M - 12) * p ≤ 3 * (M.primeFactors.card - 1) * (M / p) * p :=
    Nat.mul_le_mul_right p hb
  have h2 : 3 * (M.primeFactors.card - 1) * (M / p) * p
      = 3 * (M.primeFactors.card - 1) * M := by
    rw [mul_assoc (3 * (M.primeFactors.card - 1)), hdiv]
  have h3 : (5 * M - 12) * p ≤ 3 * (M.primeFactors.card - 1) * M := by
    rw [← h2]; exact h1
  have h4 : 4 * M ≤ 5 * M - 12 := by omega
  have h5 : 4 * M * p ≤ (5 * M - 12) * p := Nat.mul_le_mul_right p h4
  have h6 : 4 * M * p ≤ 3 * (M.primeFactors.card - 1) * M := le_trans h5 h3
  have h7 : (4 * p) * M ≤ 3 * (M.primeFactors.card - 1) * M := by
    have e : (4 * p) * M = 4 * M * p := by ring
    rw [e]; exact h6
  have hMpos : 0 < M := by omega
  exact Nat.le_of_mul_le_mul_right h7 hMpos
-- simp.AI include end: giuga_second_prime_three_quarter_card

-- simp.AI include begin: prod_odd_primes_ge sha256=c50498142f144503036f24825e32f2027374e6274b8fe140bd5c067538a46829
-- simp.AI include begin: quarter_pow_le_product sha256=35eec978dabe493dc0dcad93b43b2b05761927580c357f3974b7c7ca445cdd7e
-- simp.AI include begin: three_mul_pow_le_four_pow_mul_product sha256=459b0bb390db6cd107d1a9d62df4de001ed4de99385a7ee409fed0a45eabac16
-- simp.AI include begin: pow_succ_le_three_mul_pow sha256=7a70472531f591ae2cd33a1525e9c8fc0df3fe33e713de500f37bc19f3f014f0
theorem pow_succ_le_three_mul_pow (k : ℕ) (hk : 1 ≤ k) : (k + 1) ^ k ≤ 3 * k ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hle : ((1 : ℝ) + 1 / k) ^ k ≤ Real.exp 1 :=
    Real.one_add_div_pow_le_exp (m := k) (x := 1) (by linarith)
  have h3 : ((1 : ℝ) + 1 / k) ^ k ≤ 3 := hle.trans (le_of_lt Real.exp_one_lt_three)
  have hdiv : ((1 : ℝ) + 1 / k) = ((k : ℝ) + 1) / k := by field_simp
  rw [hdiv] at h3
  rw [div_pow] at h3
  have hkpow : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have hreal : ((k : ℝ) + 1) ^ k ≤ 3 * (k : ℝ) ^ k := by
    rw [div_le_iff₀ hkpow] at h3
    linarith
  exact_mod_cast hreal
-- simp.AI include end: pow_succ_le_three_mul_pow

theorem three_mul_pow_le_four_pow_mul_product (k : ℕ) (hk : 14 ≤ k) :
    (3 * k) ^ k ≤ 4 ^ k * (3 ^ 5 * ∏ i ∈ Finset.range (k - 5), (3 * i + 11)) := by
  induction k, hk using Nat.le_induction with
  | base =>
      norm_num [Finset.prod_range_succ]
  | succ n hn ih =>
      have hpow := pow_succ_le_three_mul_pow n (by omega)
      have hn5 : n - 5 + 1 = (n + 1) - 5 := by omega
      have hprod : ∏ i ∈ Finset.range ((n + 1) - 5), (3 * i + 11)
          = (∏ i ∈ Finset.range (n - 5), (3 * i + 11)) * (3 * (n - 5) + 11) := by
        rw [← hn5, Finset.prod_range_succ]
      have hterm : 3 * (n - 5) + 11 = 3 * n - 4 := by omega
      rw [hprod, hterm]
      set P := ∏ i ∈ Finset.range (n - 5), (3 * i + 11)
      have hn4 : 9 * (n + 1) ≤ 4 * (3 * n - 4) := by omega
      calc (3 * (n + 1)) ^ (n + 1)
          = (3 * (n + 1)) * (3 * (n + 1)) ^ n := by
              rw [pow_succ]; ring
        _ = (3 * (n + 1)) * (3 ^ n * (n + 1) ^ n) := by
              rw [mul_pow]
        _ ≤ (3 * (n + 1)) * (3 ^ n * (3 * n ^ n)) := by
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
        _ = (9 * (n + 1)) * (3 * n) ^ n := by
              rw [mul_pow]; ring
        _ ≤ (4 * (3 * n - 4)) * (3 * n) ^ n := by
              exact Nat.mul_le_mul_right _ hn4
        _ ≤ (4 * (3 * n - 4)) * (4 ^ n * (3 ^ 5 * P)) := by
              exact Nat.mul_le_mul_left _ ih
        _ = 4 ^ (n + 1) * (3 ^ 5 * (P * (3 * n - 4))) := by
              rw [pow_succ]; ring
-- simp.AI include end: three_mul_pow_le_four_pow_mul_product

theorem quarter_pow_le_product (k : ℕ) (hk : 14 ≤ k) :
    (3 * k / 4) ^ k ≤ 3 ^ 5 * ∏ i ∈ Finset.range (k - 5), (3 * i + 11) := by
  have h := three_mul_pow_le_four_pow_mul_product k hk
  have hL : 4 * (3 * k / 4) ≤ 3 * k := by
    have := Nat.div_mul_le_self (3 * k) 4
    omega
  have hpowL : (4 * (3 * k / 4)) ^ k ≤ (3 * k) ^ k := Nat.pow_le_pow_left hL _
  rw [mul_pow] at hpowL
  have hle : 4 ^ k * (3 * k / 4) ^ k ≤ 4 ^ k * (3 ^ 5 * ∏ i ∈ Finset.range (k - 5), (3 * i + 11)) :=
    le_trans hpowL h
  exact Nat.le_of_mul_le_mul_left hle (by positivity)
-- simp.AI include end: quarter_pow_le_product

-- simp.AI include begin: odd_prime_prod_ge_P sha256=a224478e635f2a07c7da7189525d872ffa30f7180b87b87f7314e6eb3e7f52be
-- simp.AI include begin: odd_prime_finset_exists_large sha256=2d54848a8890eaa17b363b257e9e823a446508d9d7b71bd6b4e4e3797a61b95b
-- simp.AI include begin: primeCounting'_three_mul_sub_seven_le sha256=fb3d3ae458dfeecd58c9837b37693f922f1b3715d9bec852db8eb441227ac9ce
theorem primeCounting'_three_mul_sub_seven_le (j : ℕ) (hj : 6 ≤ j) :
    Nat.primeCounting' (3 * j - 7) ≤ j := by
  by_cases h6 : j = 6
  · rw [h6]; decide
  · have hj7 : 7 ≤ j := by omega
    have hbound : 5 + 2 * ((3 * j - 19) / 6 + 1) ≤ j := by omega
    have hrew : 3 * j - 7 = 12 + (3 * j - 19) := by omega
    rw [hrew]
    have h := Nat.primeCounting'_add_le (a := 6) (k := 12) (by norm_num) (by norm_num) (3 * j - 19)
    have h12 : Nat.primeCounting' 12 = 5 := by decide
    have htot : Nat.totient 6 = 2 := by decide
    rw [h12, htot] at h
    exact le_trans h hbound
-- simp.AI include end: primeCounting'_three_mul_sub_seven_le

theorem odd_prime_finset_exists_large (s : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q ∧ q ≠ 2) (hj : 6 ≤ s.card) :
    ∃ q ∈ s, 3 * s.card - 7 ≤ q := by
  by_contra hcon
  push Not at hcon
  have hsub : s ⊆ (Finset.range (3 * s.card - 7)).filter (fun q => Nat.Prime q ∧ q ≠ 2) := by
    intro q hq
    have h1 := hs q hq
    have h2 := hcon q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩
  have hcard := Finset.card_le_card hsub
  have hcard2 : ((Finset.range (3 * s.card - 7)).filter (fun q => Nat.Prime q ∧ q ≠ 2)).card
      = Nat.primeCounting' (3 * s.card - 7) - 1 := by
    have heq : (Finset.range (3 * s.card - 7)).filter (fun q => Nat.Prime q ∧ q ≠ 2)
        = (Nat.primesBelow (3 * s.card - 7)).erase 2 := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesBelow, Finset.mem_erase]
      tauto
    have h2 : 2 ∈ Nat.primesBelow (3 * s.card - 7) := by
      rw [Nat.mem_primesBelow]; exact ⟨by omega, Nat.prime_two⟩
    rw [heq, Finset.card_erase_of_mem h2, Nat.primesBelow_card_eq_primeCounting']
  have hpc : Nat.primeCounting' (3 * s.card - 7) ≤ s.card :=
    primeCounting'_three_mul_sub_seven_le s.card hj
  have hpos : 1 ≤ Nat.primeCounting' (3 * s.card - 7) := by
    have h2 : 2 ∈ Nat.primesBelow (3 * s.card - 7) := by
      rw [Nat.mem_primesBelow]; exact ⟨by omega, Nat.prime_two⟩
    have hc : 0 < (Nat.primesBelow (3 * s.card - 7)).card := Finset.card_pos.mpr ⟨2, h2⟩
    rwa [Nat.primesBelow_card_eq_primeCounting'] at hc
  omega
-- simp.AI include end: odd_prime_finset_exists_large

-- simp.AI include begin: pow_card_le_prod_aux sha256=65b525561560a5caba025fe17b72b28672e50b477b3f778659ea15989b528048
theorem odd_prime_prod_ge_P (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q ∧ q ≠ 2)
    (hk : 5 ≤ s.card) :
    3 ^ 5 * ∏ i ∈ Finset.range (s.card - 5), (3 * i + 11) ≤ ∏ q ∈ s, q := by
  have aux : ∀ k ≥ 5, ∀ t : Finset ℕ, t.card = k →
      (∀ q ∈ t, Nat.Prime q ∧ q ≠ 2) →
      3 ^ 5 * ∏ i ∈ Finset.range (k - 5), (3 * i + 11) ≤ ∏ q ∈ t, q := by
    intro k hk5
    induction k, hk5 using Nat.le_induction with
    | base =>
        intro t ht hts
        have ht5 : t.card = 5 := ht
        simp only [show (5 : ℕ) - 5 = 0 by norm_num, Finset.range_zero, Finset.prod_empty, mul_one]
        have hge : ∀ x ∈ t, 3 ≤ x := by
          intro x hx
          have hpx := (hts x hx).1
          have hne := (hts x hx).2
          have := hpx.two_le
          omega
        have hp := pow_card_le_prod_aux t 3 hge
        rw [ht5] at hp
        exact hp
    | succ n hn ih =>
        intro t ht hts
        have hcard : t.card = n + 1 := ht
        have hget := odd_prime_finset_exists_large t hts (by omega)
        obtain ⟨q, hq, hqge⟩ := hget
        rw [hcard] at hqge
        have hqge' : 3 * n - 4 ≤ q := by omega
        have hs' : ∀ x ∈ t.erase q, Nat.Prime x ∧ x ≠ 2 := by
          intro x hx
          exact hts x (Finset.mem_of_mem_erase hx)
        have hcard' : (t.erase q).card = n := by
          rw [Finset.card_erase_of_mem hq, hcard]; omega
        have ih' := ih (t.erase q) hcard' hs'
        have hprod : ∏ x ∈ t, x = q * ∏ x ∈ t.erase q, x := by
          rw [Finset.mul_prod_erase t (fun x => x) hq]
        have hrange : n + 1 - 5 = (n - 5) + 1 := by omega
        rw [hrange, Finset.prod_range_succ]
        have hterm : 3 * (n - 5) + 11 = 3 * n - 4 := by omega
        rw [hterm]
        set P := ∏ i ∈ Finset.range (n - 5), (3 * i + 11)
        have hstep1 : 3 ^ 5 * (P * (3 * n - 4)) = (3 ^ 5 * P) * (3 * n - 4) := by ring
        have hstep2 : (3 ^ 5 * P) * (3 * n - 4) ≤ (∏ x ∈ t.erase q, x) * (3 * n - 4) :=
          Nat.mul_le_mul_right _ ih'
        have hstep3 : (∏ x ∈ t.erase q, x) * (3 * n - 4) ≤ (∏ x ∈ t.erase q, x) * q :=
          Nat.mul_le_mul_left _ hqge'
        have hstep4 : (∏ x ∈ t.erase q, x) * q = ∏ x ∈ t, x := by
          rw [hprod, mul_comm]
        exact le_trans (le_trans (le_trans hstep1.le hstep2) hstep3) hstep4.le
  exact aux s.card hk s rfl hs
-- simp.AI include end: odd_prime_prod_ge_P

theorem prod_odd_primes_ge (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q ∧ q ≠ 2)
    (hk : 14 ≤ s.card) :
    (3 * s.card / 4) ^ s.card ≤ ∏ q ∈ s, q := by
  have h1 := odd_prime_prod_ge_P s hs (by omega)
  have h2 := quarter_pow_le_product s.card hk
  exact le_trans h2 h1
-- simp.AI include end: prod_odd_primes_ge

-- simp.AI include begin: card_ge_twenty_of_deriv_two_mul_sub_four sha256=f93e34365a26076df76e8987908cff0334750f585949cb71fa1c8ba7580c641d
-- assembly

-- simp.AI include begin: card_ge_eighteen_of_deriv_two_mul_sub_four sha256=ee3fe9991e5d7bc3b86f8c5db87d0b5e670f270ee02574fa500290d9260c94c1
-- assembly

-- simp.AI include begin: not_deriv_two_mul_sub_four_card_le_sixteen sha256=5f92ee04fadcb1b5d0257d59920177e3f9e4fc02a90ce4c8be2ad2709d67bd32
-- assembly

-- simp.AI include begin: inv_sum_eq_div sha256=fe107217f444fd926833b1a3cbe4a3b21f6fc63e93058cab2a7dae9787bcc691
theorem inv_sum_eq_div (M : ℕ) (hM : 2 ≤ M) (hsq : Squarefree M) : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by
  have hM0 : (M : ℚ) ≠ 0 := by positivity
  have hstep : ∀ p ∈ M.primeFactors, (p : ℚ)⁻¹ = ((M / p : ℕ) : ℚ) / M := by
    intro p hp
    have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
    have hpne : (p : ℚ) ≠ 0 := by
      have h := hpP.ne_zero
      exact_mod_cast h
    have hmul : (p : ℚ) * ((M / p : ℕ) : ℚ) = (M : ℚ) := by
      have h := Nat.mul_div_cancel' hpdvd
      exact_mod_cast h
    have h1 : (p : ℚ)⁻¹ * (M : ℚ) = ((M / p : ℕ) : ℚ) := by
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
    rw [eq_div_iff hM0]
    exact h1
  calc ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹
      = ∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ) / M := Finset.sum_congr rfl hstep
    _ = (∑ p ∈ M.primeFactors, ((M / p : ℕ) : ℚ)) / M := by rw [Finset.sum_div]
    _ = ((∑ p ∈ M.primeFactors, M / p : ℕ) : ℚ) / M := by rw [Nat.cast_sum]
-- simp.AI include end: inv_sum_eq_div

-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
theorem sum_inv_le_nth (r : ℕ → Prop) [DecidablePred r] (hinf : (Set.ofPred r).Infinite)
    (hpos : ∀ x, r x → 0 < x) :
    ∀ (n : ℕ) (T : Finset ℕ), T.card = n → (∀ p ∈ T, r p) →
      ∑ p ∈ T, (p : ℚ)⁻¹ ≤ ∑ i ∈ Finset.range n, ((Nat.nth r i : ℕ) : ℚ)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hcard hT
    by_cases hTne : T.Nonempty
    · set m := T.max' hTne with hmdef
      have hmT : m ∈ T := Finset.max'_mem T hTne
      have hrm : r m := hT m hmT
      have hle : ∀ x ∈ T, x ≤ m := fun x hx => Finset.le_max' T x hx
      have hsub : T ⊆ (Finset.range (m + 1)).filter r := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (hle x hx), hT x hx⟩
      have hcardle : T.card ≤ Nat.count r (m + 1) := by
        have h1 := Finset.card_le_card hsub
        have h2 : ((Finset.range (m + 1)).filter r).card = Nat.count r (m + 1) := by
          rw [Nat.count_eq_card_filter_range]
        rw [h2] at h1
        exact h1
      have hcount : Nat.count r (m + 1) = Nat.count r m + 1 :=
        Nat.count_succ_eq_succ_count hrm
      have hcardpos : 0 < n := by rw [← hcard]; exact Finset.card_pos.mpr hTne
      have hn1 : n - 1 ≤ Nat.count r m := by
        have hh := hcardle
        rw [hcard, hcount] at hh
        omega
      have hnth_le : Nat.nth r (n - 1) ≤ m := by
        have h0 : Nat.nth r (Nat.count r m) = m := Nat.nth_count hrm
        rw [← h0]
        exact Nat.nth_monotone hinf hn1
      have hnth_pos : 0 < Nat.nth r (n - 1) := hpos _ (Nat.nth_mem_of_infinite hinf (n - 1))
      have hinv : (m : ℚ)⁻¹ ≤ ((Nat.nth r (n - 1) : ℕ) : ℚ)⁻¹ := by
        have h1 : ((Nat.nth r (n - 1) : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hnth_le
        have h2 : (0 : ℚ) < ((Nat.nth r (n - 1) : ℕ) : ℚ) := by exact_mod_cast hnth_pos
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le h2 h1
      have hsplit : (m : ℚ)⁻¹ + ∑ p ∈ T.erase m, (p : ℚ)⁻¹ = ∑ p ∈ T, (p : ℚ)⁻¹ :=
        Finset.add_sum_erase T (fun p : ℕ => (p : ℚ)⁻¹) hmT
      have hcarderase : (T.erase m).card = n - 1 := by
        rw [Finset.card_erase_of_mem hmT, hcard]
      have hT' : ∀ p ∈ T.erase m, r p := fun p hp => hT p (Finset.mem_of_mem_erase hp)
      have ih' := ih (n - 1) (by omega) (T.erase m) hcarderase hT'
      have hrange : ∑ i ∈ Finset.range n, ((Nat.nth r i : ℕ) : ℚ)⁻¹
          = ∑ i ∈ Finset.range (n - 1), ((Nat.nth r i : ℕ) : ℚ)⁻¹
            + ((Nat.nth r (n - 1) : ℕ) : ℚ)⁻¹ := by
        have hn : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn]
        rw [Finset.sum_range_succ]
      rw [hrange, ← hsplit]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      rw [hTne]
      simp only [Finset.sum_empty]
      exact Finset.sum_nonneg (fun i _ => by positivity)
-- simp.AI include end: sum_inv_le_nth

-- simp.AI include begin: nth_values sha256=95c9d37b42be5c3ac34b418dba01950bd9d24d2281e0cd2b95daab119a1380d7
theorem nth_of_count (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

theorem nth_values :
    (Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧ Nat.nth Nat.Prime 2 = 5 ∧
      Nat.nth Nat.Prime 3 = 7 ∧ Nat.nth Nat.Prime 4 = 11 ∧ Nat.nth Nat.Prime 5 = 13 ∧
      Nat.nth Nat.Prime 6 = 17 ∧ Nat.nth Nat.Prime 7 = 19 ∧ Nat.nth Nat.Prime 8 = 23) ∧
    (Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 0 = 3 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 1 = 5 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 2 = 7 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 3 = 11 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 4 = 13 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 5 = 17 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 6 = 19 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 7 = 23 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 8 = 29 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 9 = 31 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 10 = 37 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 11 = 41 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 12 = 43 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 13 = 47 ∧
      Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) 14 = 53) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    exact nth_of_count _ _ _ (by norm_num) (by decide)
-- simp.AI include end: nth_values
theorem sum_inv_odd_prime_card_le_sixteen' (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card ≤ 16) :
    ∑ p ∈ T, (p : ℚ)⁻¹ < 6 / 5 := by
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hT' : ∀ p ∈ T, (Nat.Prime p ∧ p ≠ 2) := fun p hp => ⟨hT p hp, h2 p hp⟩
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos T.card T rfl hT'
  have h2le : ∑ i ∈ Finset.range T.card,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      ≤ ∑ i ∈ Finset.range 16,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun i _ _ => by positivity)
  have h3 : ∑ i ∈ Finset.range 16,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 6 / 5 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    have w15 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 15 = 59 :=
      nth_of_count _ 15 59 (by norm_num) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  linarith
theorem not_deriv_two_mul_sub_four_card_le_sixteen (M : ℕ) (hsq : Squarefree M)
    (hodd : Odd M) (hcard2 : 2 ≤ M.primeFactors.card)
    (hcard16 : M.primeFactors.card ≤ 16) :
    (∑ p ∈ M.primeFactors, M / p) ≠ 2 * M - 4 := by
  intro h
  obtain ⟨p0, hp0, q0, hq0, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < M.primeFactors.card)
  have hp0p : Nat.Prime p0 := Nat.prime_of_mem_primeFactors hp0
  have hq0p : Nat.Prime q0 := Nat.prime_of_mem_primeFactors hq0
  have hp0d : p0 ∣ M := Nat.dvd_of_mem_primeFactors hp0
  have hq0d : q0 ∣ M := Nat.dvd_of_mem_primeFactors hq0
  have hcop : Nat.Coprime p0 q0 := (Nat.coprime_primes hp0p hq0p).mpr hpq
  have hpqdvd : p0 * q0 ∣ M := hcop.mul_dvd_of_dvd_of_dvd hp0d hq0d
  have h3p : 3 ≤ p0 := by
    have h2 : p0 ≠ 2 := by
      intro h2; rw [h2] at hp0d
      obtain ⟨c, hc⟩ := hp0d
      obtain ⟨k, hk⟩ := hodd
      omega
    have := hp0p.two_le
    omega
  have h3q : 3 ≤ q0 := by
    have h2 : q0 ≠ 2 := by
      intro h2; rw [h2] at hq0d
      obtain ⟨c, hc⟩ := hq0d
      obtain ⟨k, hk⟩ := hodd
      omega
    have := hq0p.two_le
    omega
  have h9 : 9 ≤ p0 * q0 := Nat.mul_le_mul h3p h3q
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0, Nat.primeFactors_zero, Finset.card_empty] at hcard2
      omega
    · exact hpos
  have hM9 : 9 ≤ M := le_trans h9 (Nat.le_of_dvd hMpos hpqdvd)
  have hM2 : 2 ≤ M := by omega
  have hodd2 : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hp2
    have hd : 2 ∣ M := by rw [← hp2]; exact Nat.dvd_of_mem_primeFactors hp
    obtain ⟨c, hc⟩ := hd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hupper : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ < 6 / 5 :=
    sum_inv_odd_prime_card_le_sixteen' M.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) hodd2 hcard16
  have hS := inv_sum_eq_div M hM2 hsq
  have hval : ∑ p ∈ M.primeFactors, (p : ℚ)⁻¹ = 2 - 4 / (M : ℚ) := by
    rw [hS, h]
    have h4 : 4 ≤ 2 * M := by omega
    have hcast : ((2 * M - 4 : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
      rw [Nat.cast_sub h4]
      push_cast
      ring
    rw [hcast]
    have hMq : (M : ℚ) ≠ 0 := by
      have : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
      linarith
    field_simp
  have hM9q : (9 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM9
  have hlow : (6 : ℚ) / 5 < 2 - 4 / (M : ℚ) := by
    have hinv : (1 : ℚ) / (M : ℚ) ≤ (1 : ℚ) / 9 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 9) hM9q
    have hdiv : (4 : ℚ) / (M : ℚ) ≤ 4 / 9 := by
      rw [div_eq_mul_one_div (4 : ℚ) (M : ℚ), div_eq_mul_one_div (4 : ℚ) 9]
      linarith [hinv]
    linarith
  rw [hval] at hupper
  linarith
-- simp.AI include end: not_deriv_two_mul_sub_four_card_le_sixteen

-- simp.AI include begin: odd_sum_div_odd_iff_card sha256=6f73e33a36ad96d2a3a50840c1b8452ad31f362b77a49ed1862889144d75750e
theorem odd_sum_div_odd_iff_card (N : ℕ) (hN : Odd N) :
    Odd (∑ q ∈ N.primeFactors, N / q) ↔ Odd N.primeFactors.card := by
  have hfilter : N.primeFactors.filter (fun q => Odd (N / q)) = N.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq).2.1
    have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_dvd
    have hoddmul : Odd (q * (N / q)) := by rwa [hmul]
    exact (Nat.odd_mul.mp hoddmul).2
  have h := Finset.odd_sum_iff_odd_card_odd (s := N.primeFactors) (f := fun q => N / q)
  simpa [hfilter] using h
-- simp.AI include end: odd_sum_div_odd_iff_card
theorem card_ge_eighteen_of_deriv_two_mul_sub_four (M : ℕ) (hsq : Squarefree M)
    (hodd : Odd M) (hcard2 : 2 ≤ M.primeFactors.card)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) :
    18 ≤ M.primeFactors.card := by
  by_contra hle
  have hlt : M.primeFactors.card < 18 := not_le.mp hle
  have hM2 : 2 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0, Nat.primeFactors_zero, Finset.card_empty] at hcard2
      omega
    · have h1 : M ≠ 1 := by
        intro h1
        rw [h1, Nat.primeFactors_one, Finset.card_empty] at hcard2
        omega
      omega
  have hEvenSum : Even (∑ q ∈ M.primeFactors, M / q) := by
    rw [h]
    exact ⟨M - 2, by omega⟩
  have hnc : ¬ Odd M.primeFactors.card := by
    intro hc
    have hso : Odd (∑ q ∈ M.primeFactors, M / q) :=
      (odd_sum_div_odd_iff_card M hodd).mpr hc
    obtain ⟨k, hk⟩ := hso
    obtain ⟨j, hj⟩ := hEvenSum
    omega
  have hmod : M.primeFactors.card % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one M.primeFactors.card with h' | h'
    · exact h'
    · exfalso
      exact hnc ⟨M.primeFactors.card / 2, by omega⟩
  have hEven : Even M.primeFactors.card := by
    refine ⟨M.primeFactors.card / 2, ?_⟩
    have hdm := Nat.div_add_mod M.primeFactors.card 2
    omega
  obtain ⟨r, hr⟩ := hEven
  exact not_deriv_two_mul_sub_four_card_le_sixteen M hsq hodd hcard2 (by omega) h
-- simp.AI include end: card_ge_eighteen_of_deriv_two_mul_sub_four

-- simp.AI include begin: even_card_of_odd_deriv_two_mul_sub_four sha256=73d9b56b6120eb7fe060f582456579c10378a5b9a379891893905d1ac037a37c
-- assembly

-- simp.AI include begin: odd_sum_div_odd_iff_card sha256=6f73e33a36ad96d2a3a50840c1b8452ad31f362b77a49ed1862889144d75750e
theorem even_card_of_odd_deriv_two_mul_sub_four (M : ℕ) (hodd : Odd M)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : Even M.primeFactors.card := by
  have hD : ¬ Odd (∑ q ∈ M.primeFactors, M / q) := by
    rw [h]
    rintro ⟨k, hk⟩
    omega
  have hiff : Odd (∑ q ∈ M.primeFactors, M / q) ↔ Odd M.primeFactors.card :=
    odd_sum_div_odd_iff_card M hodd
  have hnot : ¬ Odd M.primeFactors.card := fun hc => hD (hiff.mpr hc)
  exact Nat.not_odd_iff_even.mp hnot
-- simp.AI include end: even_card_of_odd_deriv_two_mul_sub_four

-- simp.AI include begin: no_odd_squarefree_deriv_two_mul_sub_four_card_even_small_modfour sha256=fc15e233596da93278d217a2cfb1898c000aceddc2d5c050b0b26629b001bc3a
-- assembly

-- simp.AI include begin: sum_inv_le_nth sha256=453c3fe6606c99ca549ffecd3c692a2ff9b864cc4d7a923e809d0247a603cd78
theorem nth_odd_prime_values_15_17 :
    Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 15 = 59 ∧
    Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 16 = 61 ∧
    Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 17 = 67 := by
  refine ⟨?_, ?_, ?_⟩ <;> exact nth_of_count _ _ _ (by norm_num) (by decide)

theorem sum_inv_odd_prime_card_le_eighteen (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (h2 : ∀ p ∈ T, p ≠ 2) (hcard : T.card = 18) :
    ∑ p ∈ T, (p : ℚ)⁻¹ < 3 / 2 := by
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    have h1 : ({p : ℕ | Nat.Prime p} \ ({2} : Set ℕ)).Infinite :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    refine h1.mono ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  have hpos : ∀ x : ℕ, (Nat.Prime x ∧ x ≠ 2) → 0 < x := fun x hx => hx.1.pos
  have hT' : ∀ p ∈ T, (Nat.Prime p ∧ p ≠ 2) := fun p hp => ⟨hT p hp, h2 p hp⟩
  have h1 := sum_inv_le_nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) hinf hpos T.card T rfl hT'
  have h3 : ∑ i ∈ Finset.range 18,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 3 / 2 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := nth_values.2
    obtain ⟨v15, v16, v17⟩ := nth_odd_prime_values_15_17
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [v17, v16, v15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    norm_num
  rw [hcard] at h1
  linarith

theorem no_odd_squarefree_deriv_two_mul_sub_four_card_even_small_modfour (M : ℕ)
    (hsq : Squarefree M) (hodd : Odd M) (hcard : M.primeFactors.card = 18)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : False := by
  have hM2 : 2 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0, Nat.primeFactors_zero, Finset.card_empty] at hcard
      omega
    · have h1 : M ≠ 1 := by
        intro h1
        rw [h1, Nat.primeFactors_one, Finset.card_empty] at hcard
        omega
      omega
  have hinv := inv_sum_eq_div M hM2 hsq
  rw [h] at hinv
  have hT : ∀ p ∈ M.primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have h2 : ∀ p ∈ M.primeFactors, p ≠ 2 := by
    intro p hp hp2
    subst hp2
    have hd : 2 ∣ M := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨j, hj⟩ := hd
    omega
  have hup := sum_inv_odd_prime_card_le_eighteen M.primeFactors hT h2 hcard
  have hlt : ((2 * M - 4 : ℕ) : ℚ) / M < 3 / 2 := by
    rw [← hinv]
    exact hup
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    have h0 : (0 : ℕ) < M := by omega
    exact_mod_cast h0
  have hM8 : (M : ℚ) < 8 := by
    have hsub : ((2 * M - 4 : ℕ) : ℚ) = 2 * (M : ℚ) - 4 := by
      have h4 : 4 ≤ 2 * M := by omega
      rw [Nat.cast_sub h4]
      push_cast
      ring
    rw [hsub] at hlt
    have hmul : 2 * (2 * (M : ℚ) - 4) < 3 * (M : ℚ) := by
      have h3 := (div_lt_iff₀ hMpos).mp hlt
      linarith
    linarith
  have hMlt8 : M < 8 := by exact_mod_cast hM8
  have hsub : M.primeFactors ⊆ ({3, 5, 7} : Finset ℕ) := by
    intro p hp
    have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hMne : M ≠ 0 := by omega
    have hple : p ≤ M := Nat.le_of_dvd (by omega) hpM
    have hne2 := h2 p hp
    have hp7 : p ≤ 7 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases p
    · norm_num at hpprime
    · norm_num at hpprime
    · exact absurd rfl hne2
    · decide
    · norm_num at hpprime
    · decide
    · norm_num at hpprime
    · decide
  have hc := Finset.card_le_card hsub
  have h3 : ({3, 5, 7} : Finset ℕ).card = 3 := by decide
  omega
-- simp.AI include end: no_odd_squarefree_deriv_two_mul_sub_four_card_even_small_modfour
theorem card_ge_twenty_of_deriv_two_mul_sub_four (M : ℕ) (hsq : Squarefree M) (hodd : Odd M)
    (hcard2 : 2 ≤ M.primeFactors.card)
    (h : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4) : 20 ≤ M.primeFactors.card := by
  have h18 : 18 ≤ M.primeFactors.card :=
    card_ge_eighteen_of_deriv_two_mul_sub_four M hsq hodd hcard2 h
  have heven : Even M.primeFactors.card :=
    even_card_of_odd_deriv_two_mul_sub_four M hodd h
  have hne : M.primeFactors.card ≠ 18 := fun hc =>
    no_odd_squarefree_deriv_two_mul_sub_four_card_even_small_modfour M hsq hodd hc h
  obtain ⟨k, hk⟩ := heven
  omega
-- simp.AI include end: card_ge_twenty_of_deriv_two_mul_sub_four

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

theorem giuga_second_prime_size_vs_card (M r p : ℕ) (hM : 12 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    (3 * (M.primeFactors.card - 1) / 4) ^ (M.primeFactors.card - 1) ≤ M / r := by
  have hcardpos : 0 < M.primeFactors.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hcard2 : 2 ≤ M.primeFactors.card := by
    by_contra hlt
    have hcard1 : M.primeFactors.card = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    have hra : r = a := Finset.mem_singleton.mp (ha ▸ hr)
    have hpf : M.primeFactors = {r} := by rw [ha, hra]
    have hprodall : ∏ q ∈ M.primeFactors, q = M := Nat.prod_primeFactors_of_squarefree hsq
    have hsum : (∑ q ∈ M.primeFactors, M / q) = M / r := by
      rw [hpf]
      simp
    have hMr : M / r = 1 := by
      have hMprod : M = r := by
        rw [← hprodall, hpf]
        simp
      rw [hMprod]
      have hrpos : 0 < r := Nat.pos_of_mem_primeFactors hr
      exact Nat.div_self hrpos
    omega
  have hcard20 := card_ge_twenty_of_deriv_two_mul_sub_four M hsq hodd hcard2 hderiv
  have hsodderase : ∀ q ∈ M.primeFactors.erase r, Nat.Prime q ∧ q ≠ 2 := by
    intro q hq
    have hmem : q ∈ M.primeFactors := Finset.mem_of_mem_erase hq
    refine ⟨Nat.prime_of_mem_primeFactors hmem, ?_⟩
    intro hq2
    subst hq2
    have h2dvd : 2 ∣ M := Nat.dvd_of_mem_primeFactors hmem
    have hoddmod : M % 2 = 1 := Nat.odd_iff.mp hodd
    have hzero : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
    omega
  have hk14 : 14 ≤ (M.primeFactors.erase r).card := by
    rw [Finset.card_erase_of_mem hr]
    omega
  have hL := prod_odd_primes_ge (M.primeFactors.erase r) hsodderase hk14
  have hprodall : ∏ q ∈ M.primeFactors, q = M := Nat.prod_primeFactors_of_squarefree hsq
  have hsplit : r * ∏ q ∈ M.primeFactors.erase r, q = M := by
    rw [Finset.mul_prod_erase M.primeFactors (fun q => q) hr, hprodall]
  have hrpos : 0 < r := Nat.pos_of_mem_primeFactors hr
  have hrM : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hdivmul : M / r * r = M := Nat.div_mul_cancel hrM
  have hprodcomm : (∏ q ∈ M.primeFactors.erase r, q) * r = M := by
    rw [mul_comm, hsplit]
  have hquot : M / r = ∏ q ∈ M.primeFactors.erase r, q :=
    Nat.eq_of_mul_eq_mul_right hrpos (by rw [hdivmul, hprodcomm])
  rw [hquot]
  rwa [Finset.card_erase_of_mem hr] at hL
