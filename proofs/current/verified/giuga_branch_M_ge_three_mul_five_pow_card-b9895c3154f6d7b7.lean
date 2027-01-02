-- simp.AI include begin: giuga_branch_cofactor_ge_five_pow sha256=0fe110b9167490ab16b153fd6ec6cbe001fd45188508887f8667f76f47afe442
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
    exact h.trans (prod_primeFactors_squarefree M hsq).symm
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

theorem giuga_branch_cofactor_ge_five_pow (M r p : ℕ) (hM : 12 ≤ M) (hodd : Odd M) (hsq : Squarefree M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors) (hne : p ≠ r)
    (hleast : ∀ q ∈ M.primeFactors, r ≤ q)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    5 ^ (M.primeFactors.card - 1) ≤ M / r := by
  have h1 := giuga_second_prime_pow_le M r p hsq hr hp hsecond
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrne2 : r ≠ 2 := by
    intro h2
    subst h2
    have hd : 2 ∣ M := Nat.dvd_of_mem_primeFactors hr
    have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hone : M % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hr3 : 3 ≤ r := by have := hrprime.two_le; omega
  have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hrle : r ≤ p := hleast p hp
  have hlt : r < p := lt_of_le_of_ne hrle (Ne.symm hne)
  have hpne4 : p ≠ 4 := by
    intro h4
    rw [h4] at hpr
    norm_num at hpr
  have hp5 : 5 ≤ p := by have := hpr.two_le; omega
  have h5 : 5 ^ (M.primeFactors.card - 1) ≤ p ^ (M.primeFactors.card - 1) :=
    Nat.pow_le_pow_left hp5 _
  exact le_trans h5 h1
-- simp.AI include end: giuga_branch_cofactor_ge_five_pow

theorem giuga_branch_M_ge_three_mul_five_pow_card (M r p : ℕ) (hM : 12 ≤ M) (hodd : Odd M)
    (hsq : Squarefree M)
    (hderiv : (∑ q ∈ M.primeFactors, M / q) = 2 * M - 4)
    (hr : r ∈ M.primeFactors) (hp : p ∈ M.primeFactors) (hne : p ≠ r)
    (hleast : ∀ q ∈ M.primeFactors, r ≤ q)
    (hsecond : ∀ q ∈ M.primeFactors, q ≠ r → p ≤ q) :
    3 * 5 ^ (M.primeFactors.card - 1) ≤ M := by
  have hcof := giuga_branch_cofactor_ge_five_pow M r p hM hodd hsq hderiv hr hp hne hleast hsecond
  have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr2 : r ≠ 2 := by
    intro h2
    subst h2
    have hd : 2 ∣ M := Nat.dvd_of_mem_primeFactors hr
    have hmod : M % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hone : M % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hr3 : 3 ≤ r := by have := hrprime.two_le; omega
  have hrM : r ∣ M := Nat.dvd_of_mem_primeFactors hr
  have hdiv : M / r * r = M := Nat.div_mul_cancel hrM
  have hmul : 3 * 5 ^ (M.primeFactors.card - 1) ≤ r * (M / r) :=
    Nat.mul_le_mul hr3 hcof
  have hrcomm : r * (M / r) = M := by rw [mul_comm, hdiv]
  calc 3 * 5 ^ (M.primeFactors.card - 1) ≤ r * (M / r) := hmul
    _ = M := hrcomm
