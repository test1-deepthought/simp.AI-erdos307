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
